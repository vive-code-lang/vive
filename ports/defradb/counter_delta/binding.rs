use super::{CounterDelta, NumericKind};
use defra_core::{Error, Result};
use document::NormalValue;

#[allow(unused_mut)]
mod generated {
    include!("vive_counter_delta_generated.rs");
}

struct BytesHost;

impl generated::Host for BytesHost {
    type Byte = u8;

    fn byte_value(byte: &u8) -> u64 {
        u64::from(*byte)
    }
}

fn kind_tag(kind: NumericKind) -> u64 {
    match kind {
        NumericKind::Int64 => 0,
        NumericKind::Float32 => 1,
        NumericKind::Float64 => 2,
    }
}

pub(super) fn checked_value(
    delta: &CounterDelta,
    kind: NumericKind,
    allow_decrement: bool,
) -> Result<NormalValue> {
    let result = generated::evaluate::<BytesHost>(
        kind_tag(kind), kind_tag(delta.kind), allow_decrement, &delta.data,
    );
    match result {
        (true, bits) => Ok(match kind {
            NumericKind::Int64 => NormalValue::Int(bits as i64),
            NumericKind::Float32 => NormalValue::Float32(f32::from_bits(bits as u32)),
            NumericKind::Float64 => NormalValue::Float64(f64::from_bits(bits)),
        }),
        (false, 0) => Err(Error::MergeError(format!(
            "numeric kind mismatch for field '{}': counter is {:?}, delta is {:?}",
            delta.field_name, kind, delta.kind
        ))),
        (false, 1) => Err(Error::MergeError("decrement not allowed".into())),
        (false, width) => Err(Error::MergeError(format!(
            "invalid {kind:?} data length: expected {width}, got {}",
            delta.data.len()
        ))),
    }
}
