use crate::mapper::{OrderBy, OrderCondition, OrderDirection};
use schema::{IndexDescription, IndexedFieldDescription};

#[path = "vive_ordering_generated.rs"]
mod generated;

struct DefraHost<const SHORT: bool>;

impl<const SHORT: bool> generated::Host for DefraHost<SHORT> {
    const INLINE_TEXT: bool = SHORT;
    type Order = OrderBy;
    type Condition = OrderCondition;
    type Index = IndexDescription;
    type IndexField = IndexedFieldDescription;

    #[inline]
    fn order_conditions(order: &OrderBy) -> &[OrderCondition] {
        &order.conditions
    }

    #[inline]
    fn condition_fields(condition: &OrderCondition) -> &[String] {
        &condition.fields
    }

    #[inline]
    fn condition_desc(condition: &OrderCondition) -> bool {
        condition.direction == OrderDirection::Desc
    }

    #[inline]
    fn index_fields(index: &IndexDescription) -> &[IndexedFieldDescription] {
        &index.fields
    }

    #[inline]
    fn indexfield_name(field: &IndexedFieldDescription) -> &str {
        field.name.as_str()
    }

    #[inline]
    fn indexfield_desc(field: &IndexedFieldDescription) -> bool {
        field.descending
    }
}

use std::sync::{Arc, OnceLock, RwLock};

use rapidhash::{HashMapExt, RapidHashMap};
use schema::CollectionVersion;

#[path = "vive_ordering_keys.rs"]
mod keys;

fn decision((ok, value): (bool, u64)) -> (bool, bool) {
    match (ok, value) {
        (true, 0) => (false, false),
        (true, 1) => (true, false),
        (true, 2) => (true, true),
        _ => unreachable!("invalid checked ordering decision"),
    }
}

fn compare_names<const SHORT: bool>(order: &OrderBy, index: &IndexDescription) -> (bool, bool) {
    decision(generated::evaluate::<DefraHost<SHORT>>(order, index))
}

pub(super) fn evaluate(order: &OrderBy, index: &IndexDescription) -> (bool, bool) {
    compare_names::<false>(order, index)
}

fn short_names(index: &IndexDescription) -> bool {
    index.fields.iter().all(|f| f.name.len() <= generated::INLINE_TEXT_BYTES)
}

fn compare_index(order: &OrderBy, index: &IndexDescription, bounded: bool) -> (bool, bool) {
    if bounded { compare_names::<true>(order, index) } else { evaluate(order, index) }
}

struct Candidate {
    ordinal: usize,
    short_names: bool,
    keys: Vec<u64>,
}

// Each set of identities belongs to one immutable collection version.
struct BoundIndexes {
    names: RapidHashMap<String, u64>,
    by_first: Vec<Vec<Candidate>>,
}

impl BoundIndexes {
    fn new(indexes: &[IndexDescription]) -> Self {
        let mut names = RapidHashMap::new();
        let mut by_first = Vec::new();
        for (ordinal, index) in indexes.iter().enumerate() {
            let mut keys = Vec::with_capacity(index.fields.len());
            for field in &index.fields {
                let id = match names.get(&field.name) {
                    Some(&id) => id,
                    None => {
                        let id = names.len() as u64;
                        names.insert(field.name.clone(), id);
                        by_first.push(Vec::new());
                        id
                    }
                };
                keys.push(id << 1 | u64::from(field.descending));
            }
            if let Some(&first) = keys.first() {
                by_first[(first >> 1) as usize].push(Candidate { ordinal, keys, short_names: short_names(index) });
            }
        }
        Self { names, by_first }
    }

    fn key(&self, c: &OrderCondition) -> Option<u64> {
        let [name] = c.fields.as_slice() else { return None };
        Some(self.names.get(name)? << 1 | u64::from(c.direction == OrderDirection::Desc))
    }

    fn first(&self, order: &OrderBy, indexes: &[IndexDescription]) -> Option<(usize, bool)> {
        let (head, rest) = order.conditions.split_first()?;
        let first = self.key(head)?;
        let mut candidates = self.by_first[(first >> 1) as usize].iter()
            .filter(|i| i.keys.len() >= order.conditions.len());
        let mut probe = candidates.clone();
        let only = probe.next()?;
        if probe.next().is_none() {
            // A single candidate needs no query-key allocation.
            let (ok, reverse) = compare_index(order, &indexes[only.ordinal], only.short_names);
            return ok.then_some((only.ordinal, reverse));
        }
        let mut query = Vec::with_capacity(order.conditions.len());
        query.push(first);
        for field in rest { query.push(self.key(field)?); }
        candidates.find_map(|index| {
            let (ordered, reverse) = decision(keys::evaluate(&query, &index.keys));
            ordered.then_some((index.ordinal, reverse))
        })
    }
}

enum Ordering {
    One { short_names: bool },
    Many(BoundIndexes),
}

struct Schema {
    // Holding the Arc keeps its address unique for the lifetime of this catalog.
    version: Arc<CollectionVersion>,
    ordering: OnceLock<Ordering>,
}

#[derive(Default)]
pub(in crate::planner) struct OrderingCatalog(RwLock<RapidHashMap<usize, Schema>>);

impl OrderingCatalog {
    pub(in crate::planner) fn first<'a>(
        &self,
        order: &OrderBy,
        version: &'a CollectionVersion,
        collections: &RapidHashMap<String, Arc<CollectionVersion>>,
    ) -> Option<(&'a IndexDescription, bool)> {
        if order.conditions.is_empty() { return None }
        let id = version as *const _ as usize;
        if let Some(schema) = self.0.read().unwrap().get(&id) {
            return schema.first(order).map(|(i, reverse)| (&version.indexes[i], reverse));
        }
        // An unused or one-shot schema needs no dictionary. Register immutable
        // versions on demand; a second lookup is the first opportunity for reuse.
        if let Some(owner) = collections.get(&version.name).filter(|v| std::ptr::eq(v.as_ref(), version)) {
            self.0.write().unwrap().entry(id).or_insert_with(|| Schema {
                version: owner.clone(),
                ordering: OnceLock::new(),
            });
        }
        version.indexes.iter().find_map(|index| {
            let (ok, reverse) = evaluate(order, index);
            ok.then_some((index, reverse))
        })
    }
}

impl Schema {
    fn first(&self, order: &OrderBy) -> Option<(usize, bool)> {
        let indexes = &self.version.indexes;
        match self.ordering.get_or_init(|| match indexes.as_slice() {
            [index] => Ordering::One {
                short_names: short_names(index),
            },
            _ => Ordering::Many(BoundIndexes::new(indexes)),
        }) {
            Ordering::One { short_names } => {
                let index = &indexes[0];
                let (ok, reverse) = compare_index(order, index, *short_names);
                ok.then_some((0, reverse))
            }
            Ordering::Many(bound) => bound.first(order, indexes),
        }
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::mapper::OrderDirection::{Asc, Desc};

    #[test]
    fn replacing_a_schema_with_the_same_name_preserves_new_directions() {
        let version = |reverse| {
            let mut v = CollectionVersion::new("users", "", "users", Vec::new());
            v.indexes.push(IndexDescription::new("x").with_field("x", reverse));
            Arc::new(v)
        };
        let old = version(false);
        let mut schemas = RapidHashMap::new();
        schemas.insert("users".to_owned(), old.clone());
        let catalog = OrderingCatalog::default();
        let order = OrderBy::new().with_condition(OrderCondition::new("x", Asc));
        assert!(!catalog.first(&order, &old, &schemas).unwrap().1);
        assert!(!catalog.first(&order, &old, &schemas).unwrap().1);
        let new = version(true);
        schemas.insert("users".to_owned(), new.clone());
        assert!(catalog.first(&order, &new, &schemas).unwrap().1);
    }

    #[test]
    fn bound_candidates_preserve_prefix_order_and_reversal() {
        let indexes = vec![
            IndexDescription::new("empty"),
            IndexDescription::new("other").with_field("other", false),
            IndexDescription::new("one").with_field("x", true),
            IndexDescription::new("two").with_field("x", false).with_field("亲\0", true),
            IndexDescription::new("three").with_field("x", true).with_field("亲\0", true),
        ];
        let bound = BoundIndexes::new(&indexes);
        for name in ["x", "other", "absent", "亲\0"] {
            for direction in [Asc, Desc] {
                let first = OrderCondition::new(name, direction);
                for tail in [vec![], vec![OrderCondition::new("亲\0", Asc)],
                    vec![OrderCondition::new("亲\0", Desc)], vec![OrderCondition::new("unknown", Asc)],
                    vec![OrderCondition { fields: vec!["x".into(), "亲\0".into()], direction: Desc }]] {
                    let mut order = OrderBy::new().with_condition(first.clone());
                    order.conditions.extend(tail);
                    let expected = indexes.iter().enumerate().find_map(|(i, index)| {
                        let (ok, reverse) = evaluate(&order, index);
                        ok.then_some((i, reverse))
                    });
                    assert_eq!(bound.first(&order, &indexes), expected);
                }
            }
        }
    }
}

