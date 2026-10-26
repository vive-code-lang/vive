use super::{is_value_compatible_with_kind, Error, Result, ScalarArrayKind};
use document::{Document, NormalValue};
use schema::{FieldDescription, FieldKind, ScalarKind};

#[allow(unused_mut)]
mod admission {
    include!("vive_field_validation.rs");
}

#[allow(unused_mut)]
mod array {
    include!("vive_field_validation_array.rs");
}

struct Field<'a> {
    definition: &'a FieldDescription,
    value: Option<&'a NormalValue>,
}

impl admission::Host for Field<'_> {
    type Field = Self;

    fn field_presence(field: &Self) -> u64 {
        match field.value {
            None => 0,
            Some(value) if value.is_nil() => 1,
            Some(_) => 2,
        }
    }

    fn field_nillable(field: &Self) -> u64 {
        field.definition.kind.is_nillable().into()
    }

    fn field_compatible(field: &Self) -> u64 {
        is_value_compatible_with_kind(field.value.unwrap(), &field.definition.kind).into()
    }

    fn field_array(field: &Self) -> u64 {
        matches!(field.definition.kind, FieldKind::ScalarArray(_)).into()
    }

    fn field_size(field: &Self) -> u64 {
        field.definition.size as u64
    }

    fn field_length(field: &Self) -> u64 {
        field.value.and_then(NormalValue::scalar_array_len)
            .map_or(u64::MAX, |length| length as u64)
    }
}

pub(super) fn validate(definition: &FieldDescription, doc: &Document) -> Result<()> {
    let name = &definition.name;
    let field = Field { definition, value: doc.get(name) };
    let (valid, error) = admission::evaluate::<Field>(name, "_docID", &field);
    if valid {
        return Ok(());
    }
    Err(Error::InvalidDocument(match error {
        1 => format!("value not provided for non-nillable field. Name: {name}"),
        2 => format!("null value provided for non-nillable field. Name: {name}"),
        3 => format!(
            "Field '{name}' has incompatible type: expected {:?}, got {:?}",
            definition.kind, field.value.unwrap()
        ),
        4 => format!(
            "array size mismatch. Actual: {}, Expected: {}",
            field.value.unwrap().scalar_array_len().unwrap_or_default(), definition.size
        ),
        _ => unreachable!(),
    }))
}

struct ArrayHost;
impl array::Host for ArrayHost {}

pub(super) fn array_compatible(value: &NormalValue, expected: ScalarArrayKind) -> bool {
    use NormalValue::*;
    let (actual, wrapped) = match value {
        BoolArray(_) => (ScalarKind::Bool, false),
        IntArray(_) => (ScalarKind::Int, false),
        Float64Array(_) => (ScalarKind::Float64, false),
        Float32Array(_) => (ScalarKind::Float32, false),
        StringArray(_) => (ScalarKind::String, false),
        TimeArray(_) => (ScalarKind::DateTime, false),
        NillableBoolArray(_) | NillableBoolElementArray(_) => (ScalarKind::Bool, true),
        NillableIntArray(_) | NillableIntElementArray(_) => (ScalarKind::Int, true),
        NillableFloat64Array(_) | NillableFloat64ElementArray(_) => (ScalarKind::Float64, true),
        NillableFloat32Array(_) | NillableFloat32ElementArray(_) => (ScalarKind::Float32, true),
        NillableStringArray(_) | NillableStringElementArray(_) => (ScalarKind::String, true),
        NillableTimeArray(_) | NillableTimeElementArray(_) => (ScalarKind::DateTime, true),
        _ => (ScalarKind::None, false),
    };
    let empty = value.scalar_array_len() == Some(0)
        || matches!(value, JsonArray(items) if items.is_empty());
    array::evaluate::<ArrayHost>(
        expected.element_kind() as u64,
        expected.has_nillable_elements().into(),
        actual as u64,
        wrapped.into(),
        empty.into(),
    ).1
}
