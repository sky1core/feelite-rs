// SPDX-License-Identifier: Apache-2.0
use feelite::{Entry, Value};

pub fn wide_lookup(rows: usize) -> (Value, String) {
    let key = "x".repeat(32_000);
    let mut entries = (0..rows)
        .map(|n| Entry {
            name: format!("row{n}").into(),
            value: Value::Null,
        })
        .collect::<Vec<_>>();
    entries.push(Entry {
        name: key.clone().into(),
        value: Value::Boolean(true),
    });
    (Value::new_context(entries).unwrap(), key)
}
