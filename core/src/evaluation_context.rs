// SPDX-License-Identifier: Apache-2.0

use std::{
    any::Any,
    marker::PhantomData,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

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

    pub fn is_cancelled(&self) -> bool {
        self.signal
            .as_ref()
            .is_some_and(CancellationSignal::is_cancelled)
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
    use std::thread;

    #[test]
    fn pending_signal_cancels_context() {
        let (context, signal) = EvaluationContext::cancellable();
        assert!(!context.is_cancelled());
        signal.cancel();
        assert!(signal.is_cancelled());
        assert!(context.is_cancelled());
    }

    #[test]
    fn cloned_contexts_and_contexts_with_value_share_cancellation() {
        let (context, signal) = EvaluationContext::cancellable();
        let with_value = context.with_value(&ContextKey::new(), 1);
        let clone = context.clone();
        let sender = signal.clone();
        thread::spawn(move || sender.cancel()).join().unwrap();
        assert!(signal.is_cancelled());
        assert!(context.is_cancelled());
        assert!(clone.is_cancelled());
        assert!(with_value.is_cancelled());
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
