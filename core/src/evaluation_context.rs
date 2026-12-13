// SPDX-License-Identifier: Apache-2.0

use std::{
    any::Any,
    error::Error,
    fmt,
    marker::PhantomData,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::Instant,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvaluationStop {
    Cancelled,
    DeadlineExceeded,
}

impl fmt::Display for EvaluationStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Cancelled => "FEEL evaluation cancelled",
            Self::DeadlineExceeded => "FEEL evaluation deadline exceeded",
        })
    }
}

impl Error for EvaluationStop {}

#[derive(Clone, Default)]
pub struct CancellationSignal(Arc<AtomicBool>);

impl CancellationSignal {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

pub struct ContextKey<T> {
    identity: Arc<()>,
    value_type: PhantomData<fn() -> T>,
}

impl<T> ContextKey<T> {
    pub fn new() -> Self {
        Self {
            identity: Arc::new(()),
            value_type: PhantomData,
        }
    }
}

impl<T> Default for ContextKey<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Clone for ContextKey<T> {
    fn clone(&self) -> Self {
        Self {
            identity: Arc::clone(&self.identity),
            value_type: PhantomData,
        }
    }
}

#[derive(Clone)]
struct ContextValue {
    key: Arc<()>,
    value: Arc<dyn Any + Send + Sync>,
}

#[derive(Clone, Default)]
pub struct EvaluationContext {
    signal: Option<CancellationSignal>,
    deadline: Option<Instant>,
    values: Arc<[ContextValue]>,
}

impl EvaluationContext {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cancellable() -> (Self, CancellationSignal) {
        let signal = CancellationSignal::default();
        (
            Self {
                signal: Some(signal.clone()),
                ..Self::default()
            },
            signal,
        )
    }

    pub fn with_deadline(&self, deadline: Instant) -> Self {
        Self {
            deadline: Some(
                self.deadline
                    .map_or(deadline, |parent| parent.min(deadline)),
            ),
            ..self.clone()
        }
    }

    pub fn deadline(&self) -> Option<Instant> {
        self.deadline
    }

    pub fn check(&self) -> Result<(), EvaluationStop> {
        if self
            .signal
            .as_ref()
            .is_some_and(CancellationSignal::is_cancelled)
        {
            return Err(EvaluationStop::Cancelled);
        }
        if self
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return Err(EvaluationStop::DeadlineExceeded);
        }
        Ok(())
    }

    pub fn with_value<T: Any + Send + Sync>(&self, key: &ContextKey<T>, value: T) -> Self {
        let mut values = self.values.to_vec();
        values.retain(|entry| !Arc::ptr_eq(&entry.key, &key.identity));
        values.push(ContextValue {
            key: Arc::clone(&key.identity),
            value: Arc::new(value),
        });
        Self {
            values: values.into(),
            signal: self.signal.clone(),
            deadline: self.deadline,
        }
    }

    pub fn value<T: Any + Send + Sync>(&self, key: &ContextKey<T>) -> Option<&T> {
        self.values
            .iter()
            .find(|entry| Arc::ptr_eq(&entry.key, &key.identity))?
            .value
            .downcast_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{thread, time::Duration};

    // a pending signal stops work via the cancellation channel.
    #[test]
    fn pre_cancel_is_distinct_from_deadline() {
        let (context, signal) = EvaluationContext::cancellable();
        assert_eq!(context.check(), Ok(()));
        signal.cancel();
        assert!(signal.is_cancelled());
        assert_eq!(context.check(), Err(EvaluationStop::Cancelled));
    }

    #[test]
    fn cloned_contexts_and_contexts_with_deadline_or_value_share_cancellation() {
        let (context, signal) = EvaluationContext::cancellable();
        let with_deadline = context.with_deadline(Instant::now() + Duration::from_secs(60));
        let with_value = context.with_value(&ContextKey::new(), 1);
        let clone = context.clone();
        let sender = signal.clone();
        thread::spawn(move || sender.cancel()).join().unwrap();
        assert!(signal.is_cancelled());
        assert_eq!(context.check(), Err(EvaluationStop::Cancelled));
        assert_eq!(clone.check(), Err(EvaluationStop::Cancelled));
        assert_eq!(with_deadline.check(), Err(EvaluationStop::Cancelled));
        assert_eq!(with_value.check(), Err(EvaluationStop::Cancelled));
    }

    // the retained deadline stops subsequent work at its boundary.
    #[test]
    fn earlier_deadline_is_retained() {
        let first = Instant::now();
        let later = first + Duration::from_secs(60);
        let context = EvaluationContext::new().with_deadline(later);
        assert_eq!(context.check(), Ok(()));
        let child = context.with_deadline(first).with_deadline(later);
        assert_eq!(child.deadline(), Some(first));
        assert_eq!(child.check(), Err(EvaluationStop::DeadlineExceeded));
    }

    #[test]
    fn a_context_that_is_both_cancelled_and_past_its_deadline_stops() {
        let (context, signal) = EvaluationContext::cancellable();
        let context = context.with_deadline(Instant::now() - Duration::from_secs(1));
        assert_eq!(context.check(), Err(EvaluationStop::DeadlineExceeded));
        signal.cancel();
        assert!(context.check().is_err());
    }

    #[test]
    fn key_identity_is_per_key_not_per_type_and_clone_shares_it() {
        let key = ContextKey::<String>::new();
        let alias = key.clone();
        let unrelated = ContextKey::<String>::new();
        let root = EvaluationContext::new();
        let one = root.with_value(&key, "one".into());
        let two = one
            .with_value(&alias, "two".into())
            .with_value(&unrelated, "side".into());
        assert!(root.value(&key).is_none());
        assert!(one.value(&unrelated).is_none());
        assert_eq!(one.value(&alias).map(String::as_str), Some("one"));
        assert_eq!(two.value(&key).map(String::as_str), Some("two"));
        assert_eq!(two.value(&unrelated).map(String::as_str), Some("side"));
    }
}
