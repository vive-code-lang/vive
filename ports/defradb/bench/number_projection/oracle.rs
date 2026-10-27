use serde_core::de::{Deserializer, Visitor};
use serde_json::Number;
use std::fmt;
use std::io::{self, BufRead};
use std::os::raw::c_int;

extern "C" {
    fn vive_number_positive(payload: u64, out: *mut u64) -> bool;
    fn vive_number_negative(payload: u64, out: *mut u64) -> bool;
    fn vive_number_float(payload: u64, out: *mut u64) -> bool;
    fn enter_upward() -> c_int;
    fn is_upward() -> bool;
    fn restore_rounding(mode: c_int) -> bool;
}

enum Variant {
    Positive,
    Negative,
    Float,
}

impl Variant {
    fn native_entry(&self) -> (&'static str, unsafe extern "C" fn(u64, *mut u64) -> bool) {
        match self {
            Self::Positive => ("number_positive", vive_number_positive),
            Self::Negative => ("number_negative", vive_number_negative),
            Self::Float => ("number_float", vive_number_float),
        }
    }
}

// serde_json calls the matching visit method for its stored variant. No
// integer-to-float cast happens on the path from the visitor to Vive.
struct Payload;

impl<'de> Visitor<'de> for Payload {
    type Value = (Variant, u64);

    fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        formatter.write_str("a JSON number")
    }

    fn visit_u64<E>(self, x: u64) -> Result<Self::Value, E> {
        Ok((Variant::Positive, x))
    }

    fn visit_i64<E>(self, x: i64) -> Result<Self::Value, E> {
        Ok((Variant::Negative, x as u64))
    }

    fn visit_f64<E>(self, x: f64) -> Result<Self::Value, E> {
        Ok((Variant::Float, x.to_bits()))
    }
}

fn check_upward() {
    const SENTINEL: u64 = 0xdededededededede;
    let tie = (1_u64 << 53) + 1;
    let negative_zero = 1_u64 << 63;
    let previous = unsafe { enter_upward() };
    assert!(previous >= 0);
    let observations = [
        (Variant::Positive, tie, None),
        (Variant::Negative, tie.wrapping_neg(), None),
        (Variant::Float, negative_zero, Some(negative_zero)),
    ].map(|(variant, payload, expected)| {
        let (name, native) = variant.native_entry();
        let mut out = SENTINEL;
        let ok = unsafe { native(payload, &mut out) };
        (name, payload, ok, out, unsafe { is_upward() }, expected)
    });
    assert!(unsafe { restore_rounding(previous) });
    for (name, payload, ok, out, upward, expected) in observations {
        println!("{name} {payload} {ok} {out} {upward}");
        assert_eq!((ok, out, upward), (expected.is_some(), expected.unwrap_or(SENTINEL), true), "{name}");
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--upward") {
        return check_upward();
    }
    for line in io::stdin().lock().lines().map(Result::unwrap) {
        let (kind, value) = line.split_once(' ').unwrap();
        let raw = value.parse::<u64>().unwrap();
        let number = match kind {
            "u" => Number::from(raw),
            "i" => Number::from(raw as i64),
            "f" => Number::from_f64(f64::from_bits(raw)).unwrap(),
            _ => unreachable!(),
        };
        let (variant, payload) = (&number).deserialize_any(Payload).unwrap();
        let (entry, native) = variant.native_entry();
        let mut actual = 0;
        // Each generated entry borrows the output word only for this call.
        assert!(unsafe { native(payload, &mut actual) });
        let expected = number.as_f64().unwrap().to_bits();
        println!("{kind} {raw} {entry} {payload} {expected} {actual}");
    }
}
