// SPDX-License-Identifier: Apache-2.0
use feelite::{Entry, Environment, Value, ValueBuildError};

#[derive(Clone, Copy, Debug)]
enum Shape {
    Lists,
    Contexts,
    Alternating,
}

impl Shape {
    fn uses_list(self, level: usize) -> bool {
        match self {
            Self::Lists => true,
            Self::Contexts => false,
            Self::Alternating => level.is_multiple_of(2),
        }
    }

    fn build(self, height: usize) -> Result<Value, ValueBuildError> {
        (0..height).try_fold(Value::from(7), |value, level| self.wrap(value, level))
    }

    fn wrap(self, value: Value, level: usize) -> Result<Value, ValueBuildError> {
        if self.uses_list(level) {
            Value::new_list(vec![value])
        } else {
            Value::new_context(vec![Entry {
                name: "a".into(),
                value,
            }])
        }
    }
}

#[test]
fn prepared_result_returns_and_drops_on_a_two_mib_stack() {
    for shape in [Shape::Lists, Shape::Contexts, Shape::Alternating] {
        std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                let env = Environment::new(["x"]).unwrap();
                let expression = env.compile("x").unwrap();
                let mut deepest = Value::from(7);
                let height = (0..2000)
                    .find(|&level| match shape.wrap(deepest.clone(), level) {
                        Ok(next) => {
                            deepest = next;
                            false
                        }
                        Err(ValueBuildError::ResourceLimit) => true,
                        Err(other) => panic!("{shape:?} at depth {level}: {other:?}"),
                    })
                    .expect("excessive nesting should be refused");
                assert!(height > 64, "{shape:?}: refused a modest depth");
                let input = env.prepare_input([("x", deepest)]).unwrap();
                let result = expression.evaluate_prepared_value(&input).unwrap();
                drop(input);
                let mut node = &result;
                for level in (0..height).rev() {
                    node = if shape.uses_list(level) {
                        let row = node.as_list().unwrap();
                        assert_eq!(row.len(), 1);
                        &row[0]
                    } else {
                        assert_eq!(node.as_entries().unwrap().len(), 1);
                        node.get("a").unwrap()
                    };
                }
                assert_eq!(node.as_number().unwrap().to_decimal_text(8).unwrap(), "7");
                drop(result);
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
fn construction_refuses_excessive_depth_without_producing_a_value() {
    for shape in [Shape::Lists, Shape::Contexts, Shape::Alternating] {
        assert!(
            matches!(shape.build(2000), Err(ValueBuildError::ResourceLimit)),
            "{shape:?}"
        );
    }
}
