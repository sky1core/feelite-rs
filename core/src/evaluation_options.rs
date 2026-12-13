// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EvaluationOptions {
    /// Independent limit on evaluated expression nodes. Zero selects the default.
    pub max_steps: i64,
    pub max_string_bytes: i64,
    pub max_call_depth: i64,
    pub max_items: i64,
    pub max_value_bytes: i64,
    /// Limit on evaluation data throughput. Zero selects the default.
    pub max_operation_units: i64,
}
