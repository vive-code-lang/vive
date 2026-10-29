// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use query::mapper::Filter;
use query::planner::index_selection::{IndexEstimates, select_best_index_with_estimates};
use schema::{IndexDescription, IndexKind, OrderedIndexDescription};
use serde_json::{Value, json};

fn index(name: &str, fields: &[&str]) -> IndexDescription {
    fields.iter().fold(IndexDescription::new(name), |index, field| {
        index.with_field(*field, false)
    })
}

fn winner(filter: Value, indexes: &[IndexDescription], counts: &[(&str, u64)]) -> Option<usize> {
    let filter = Filter::from_conditions(filter.as_object().unwrap().clone());
    let estimates: IndexEstimates = counts.iter().map(|&(name, n)| (name.to_owned(), n)).collect();
    let best = select_best_index_with_estimates(&filter, indexes, &estimates)?;
    indexes.iter().position(|index| std::ptr::eq(index, best))
}

#[test]
fn missing_estimates_restore_the_global_shape_winner() {
    let mut vector = index("vector", &["a"]);
    vector.kind = Some(IndexKind::Vector(Default::default()));
    let indexes = [vector, index("empty", &[]), index("one", &["b"]), index("two", &["a", "b"])];
    let filter = json!({"a": {"_all": {"_eq": 1}}, "b": {"_in": [1], "_gt": 0}});
    assert_eq!(winner(filter.clone(), &indexes, &[("one", 0), ("two", u64::MAX)]), Some(2));
    assert_eq!(winner(filter.clone(), &indexes, &[("one", 0), ("unrelated", 0)]), Some(3));
    assert_eq!(winner(filter, &indexes, &[("one", 0), ("two", 0)]), Some(3));
}

#[test]
fn original_order_breaks_ties_and_unique_uses_the_stored_flag() {
    let mut resolved = index("same", &["a"]);
    resolved.kind = Some(IndexKind::Ordered(OrderedIndexDescription { unique: true }));
    let mut raw = index("same", &["a"]);
    raw.unique = true;
    raw.kind = Some(IndexKind::Ordered(OrderedIndexDescription { unique: false }));
    let indexes = [resolved.clone(), resolved, raw.clone(), raw];
    let filter = json!({"a": {"_any": {"_eq": 1}}});
    assert_eq!(winner(filter, &indexes, &[("same", 0)]), Some(2));
}

#[test]
fn secondary_none_covers_the_prefix_but_does_not_supply_equality() {
    let indexes = [index("abc", &["a", "b", "c"]), index("ac", &["a", "c"])];
    let filter = json!({"a": {"_eq": 1}, "b": {"_none": {"_eq": 1}}, "c": {"_eq": 1}});
    assert_eq!(winner(filter, &indexes, &[]), Some(0));
    let gap = json!({"a": {"_eq": 1}, "c": {"_eq": 1}});
    assert_eq!(winner(gap, &indexes, &[]), Some(1));
    let unusable = json!({"a": {"_none": {"_eq": 1}}});
    assert_eq!(winner(unusable, &indexes, &[]), None);
}

#[test]
fn estimates_can_select_the_last_of_many_indexes_on_the_same_fields() {
    let indexes: Vec<_> = (0..100).map(|i| index(&format!("index{i}"), &["a", "b", "c"])).collect();
    let estimates: Vec<_> = indexes.iter().enumerate()
        .map(|(i, index)| (index.name.as_str(), (100 - i) as u64)).collect();
    let filter = json!({"a": {"_gt": 1, "_lt": 5}, "b": {"_eq": 3}});
    assert_eq!(winner(filter, &indexes, &estimates), Some(99));
}
