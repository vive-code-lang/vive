use crate::mapper::OrderDirection;
use serde_json::Value;
use std::cmp::Ordering;

#[path = "vive_order/bytes.rs"]
mod bytes;
#[path = "vive_order/direction.rs"]
mod direction;
#[path = "vive_order/scalar.rs"]
mod scalar;

// These tags are the input representation of ranked_words in vive/order.vive.
#[repr(u64)]
enum Kind {
    Null,
    Bool,
    Number,
    String,
    Array,
    Object,
    ArrayLength,
}

fn kind(value: Option<&Value>) -> Kind {
    match value {
        None | Some(Value::Null) => Kind::Null,
        Some(Value::Bool(_)) => Kind::Bool,
        Some(Value::Number(_)) => Kind::Number,
        Some(Value::String(_)) => Kind::String,
        Some(Value::Array(_)) => Kind::Array,
        Some(Value::Object(_)) => Kind::Object,
    }
}

fn words(left: Kind, a: u64, right: Kind, b: u64) -> u64 {
    scalar::evaluate(left as u64, a, right as u64, b).expect("total ranked word comparison")
}

fn text(left: &str, right: &str) -> u64 {
    bytes::evaluate(left.as_bytes(), right.as_bytes()).expect("two complete byte views")
}

fn ascending(left: Option<&Value>, right: Option<&Value>) -> u64 {
    match (left, right) {
        (Some(Value::Number(a)), Some(Value::Number(b))) => words(
            Kind::Number,
            a.as_f64().unwrap_or(0.0).to_bits(),
            Kind::Number,
            b.as_f64().unwrap_or(0.0).to_bits(),
        ),
        (Some(Value::Bool(a)), Some(Value::Bool(b))) => {
            words(Kind::Bool, u64::from(*a), Kind::Bool, u64::from(*b))
        }
        (Some(Value::String(a)), Some(Value::String(b))) => text(a, b),
        (Some(a @ Value::Object(_)), Some(b @ Value::Object(_))) => {
            text(&a.to_string(), &b.to_string())
        }
        (Some(Value::Array(a)), Some(Value::Array(b))) => {
            for (x, y) in a.iter().zip(b) {
                let relation = ascending(Some(x), Some(y));
                if relation != 1 {
                    return relation;
                }
            }
            words(Kind::ArrayLength, a.len() as u64, Kind::ArrayLength, b.len() as u64)
        }
        (a, b) => words(kind(a), 0, kind(b), 0),
    }
}

pub(super) fn compare(
    left: Option<&Value>,
    right: Option<&Value>,
    order: OrderDirection,
) -> Ordering {
    let descending = u64::from(order == OrderDirection::Desc);
    match direction::evaluate(ascending(left, right), descending) {
        Some(0) => Ordering::Less,
        Some(1) => Ordering::Equal,
        Some(2) => Ordering::Greater,
        _ => unreachable!("invalid checked ordering result"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn projected_numbers_keep_f64_ties() {
        for (left, right) in [
            (json!(-0.0), json!(0)),
            (json!(9_007_199_254_740_992u64), json!(9_007_199_254_740_993u64)),
        ] {
            assert_eq!(compare(Some(&left), Some(&right), OrderDirection::Asc), Ordering::Equal);
        }
    }

    #[test]
    fn descending_arrays_reverse_the_first_difference_or_length() {
        let shorter = json!([null, ["é"]]);
        let longer = json!([null, ["é"], false]);
        let smaller_child = json!([null, ["a"], true]);
        for (a, b) in [(&shorter, &longer), (&smaller_child, &shorter)] {
            assert_eq!(compare(Some(a), Some(b), OrderDirection::Desc), Ordering::Greater);
        }
    }
}
