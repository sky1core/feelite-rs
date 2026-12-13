// SPDX-License-Identifier: Apache-2.0
use feelite::{Declaration, Diagnostic, DivisionMode, Environment, Program, Shape};

pub fn compile_rounded(source: &str) -> Result<Program, Diagnostic> {
    rounded_environment([] as [&str; 0]).compile(source)
}

pub fn rounded_environment(names: impl IntoIterator<Item = &'static str>) -> Environment {
    Environment::from_declarations_with_division(
        names
            .into_iter()
            .map(|name| Declaration::new(name, Shape::any())),
        DivisionMode::DivRound,
        19,
    )
    .unwrap()
}
