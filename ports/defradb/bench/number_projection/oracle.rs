use serde_core::de::{Deserializer, Visitor};
use serde_json::Number;
use std::fmt;
use std::io::{self, BufRead};
use std::os::raw::c_int;

extern "C" {
    fn vive_scalar_0(payload: u64, out: *mut u64) -> c_int;
    fn vive_scalar_1(payload: u64, out: *mut u64) -> c_int;
    fn vive_scalar_2(payload: u64, out: *mut u64) -> c_int;
}

enum Variant {
    Positive,
    Negative,
    Float,
}

impl Variant {
    fn native_entry(&self) -> (&'static str, unsafe extern "C" fn(u64, *mut u64) -> c_int) {
        match self {
            Self::Positive => ("number_positive", vive_scalar_0),
            Self::Negative => ("number_negative", vive_scalar_1),
            Self::Float => ("number_float", vive_scalar_2),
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

fn main() {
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
        assert_ne!(unsafe { native(payload, &mut actual) }, 0);
        let expected = number.as_f64().unwrap().to_bits();
        println!("{kind} {raw} {entry} {payload} {expected} {actual}");
    }
}
