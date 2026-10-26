use db::Collection;
use document::{Document, NormalValue};
use schema::{CollectionVersion, FieldDescription, FieldKind, ScalarArrayKind};

fn collection(kind: ScalarArrayKind, size: usize) -> Collection {
    let field = FieldDescription::new("1", "samples", FieldKind::ScalarArray(kind)).with_size(size);
    Collection::new(CollectionVersion::new("Readings", "v1", "readings", vec![field]))
}

#[test]
fn stored_empty_array_and_typed_empty_array_have_different_size_behavior() {
    let readings = collection(ScalarArrayKind::IntArray, 2);
    let mut doc = Document::new();
    // An empty array read from storage has lost its element kind.
    doc.set("samples", NormalValue::JsonArray(vec![]));
    readings.validate_document(&doc).unwrap();

    doc.set("samples", NormalValue::IntArray(vec![]));
    let error = readings.validate_document(&doc).unwrap_err();
    assert!(error.to_string().contains("array size mismatch. Actual: 0, Expected: 2"));
}

#[test]
fn float32_array_widens_only_to_float64_with_nonnullable_elements() {
    let mut doc = Document::new();
    doc.set("samples", NormalValue::Float32Array(vec![1.25]));
    collection(ScalarArrayKind::Float64Array, 0).validate_document(&doc).unwrap();
    let error = collection(ScalarArrayKind::NillableFloat64Array, 0)
        .validate_document(&doc).unwrap_err();
    assert!(error.to_string().contains("incompatible type"));
}
