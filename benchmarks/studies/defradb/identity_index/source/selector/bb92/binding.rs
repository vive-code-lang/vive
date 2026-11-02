// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use crate::mapper::FilterOp;
use schema::IndexDescription;

use super::{FieldCondition, IndexEstimates};

#[link(name = "vive_query", kind = "static")]
unsafe extern "C" {
    fn vive_rank_equal(
        matching: u64, vectors: u64, unique: u64, counted: u64,
        counts: *const u8, counts_len: usize, selected: *mut u64,
    ) -> bool;
    fn vive_rank_select(
        indexes: *const u8, indexes_len: usize,
        conditions: *const u8, conditions_len: usize,
        selected: *mut u64, wide: *mut u64,
    ) -> bool;
}

// Field names only need to compare equal inside this filter. The first matching
// condition supplies a batch-local identity. Zero never matches a condition.
fn field_id(conditions: &[FieldCondition], name: &str) -> u64 {
    conditions.iter().position(|condition| condition.field_name == name)
        .map_or(0, |index| index as u64 + 1)
}

// Stable wire tags. Zero is reserved for a missing array wrapper.
fn op_tag(op: FilterOp) -> u8 {
    match op {
        FilterOp::Eq => 1,
        FilterOp::Ne => 2,
        FilterOp::Gt => 3,
        FilterOp::Gte => 4,
        FilterOp::Lt => 5,
        FilterOp::Lte => 6,
        FilterOp::In => 7,
        FilterOp::Nin => 8,
        FilterOp::Like => 9,
        FilterOp::Nlike => 10,
        FilterOp::Ilike => 11,
        FilterOp::Nilike => 12,
        FilterOp::Contains => 13,
        FilterOp::ContainedIn => 14,
        FilterOp::HasKey => 15,
        FilterOp::And => 16,
        FilterOp::Or => 17,
        FilterOp::Not => 18,
        FilterOp::Any => 19,
        FilterOp::All => 20,
        FilterOp::None => 21,
    }
}

// For one equality, an index with no repeated leading field needs only one
// field-name comparison. The native selector still decides which indexes count.
fn equal_batch(indexes: &[IndexDescription], conditions: &[FieldCondition], estimates: &IndexEstimates) -> Option<u64> {
    let [condition] = conditions else { return None };
    if indexes.len() > 8 || condition.op != FilterOp::Eq || condition.array_op.is_some() {
        return None;
    }
    let (mut matching, mut vectors, mut unique) = (0u64, 0u64, 0u64);
    for (ordinal, index) in indexes.iter().enumerate() {
        if !index.fields.first().is_some_and(|field| field.name == condition.field_name) {
            continue;
        }
        if index.fields.get(1).is_some_and(|field| field.name == condition.field_name) {
            return None;
        }
        let bit = 1 << ordinal;
        matching |= bit;
        if index.is_vector() { vectors |= bit; }
        if index.unique { unique |= bit; }
    }
    let mut counts = [0u64; 8];
    let mut counted = 0;
    if !estimates.is_empty() && matching.count_ones() > 1 {
        let mut remaining = matching;
        while remaining != 0 {
            let i = remaining.trailing_zeros() as usize;
            if let Some(count) = estimates.get(indexes[i].name.as_str()) {
                counts[i] = count.to_le();
                counted |= 1 << i;
            }
            remaining &= remaining - 1;
        }
    }
    let mut selected = 0;
    let valid = unsafe {
        vive_rank_equal(matching, vectors, unique, counted, counts.as_ptr().cast(), indexes.len() * 8, &mut selected)
    };
    assert!(valid, "invalid compact equality batch");
    Some(selected)
}

pub(super) fn select(
    indexes: &[IndexDescription],
    conditions: &[FieldCondition],
    estimates: &IndexEstimates,
) -> Option<usize> {
    if let Some(selected) = equal_batch(indexes, conditions, estimates) {
        return selected.checked_sub(1).map(|ordinal| ordinal as usize);
    }
    const HEADER: usize = 17;
    const CONDITION: usize = 10;
    let index_len = indexes.iter().map(|index| HEADER + 8 * index.fields.len()).sum::<usize>();
    let size = index_len + CONDITION * conditions.len();
    let mut inline = [0; 2048];
    let mut heap;
    let batch = if size <= inline.len() {
        &mut inline[..size]
    } else {
        heap = vec![0; size];
        &mut heap
    };
    let (index_bytes, condition_bytes) = batch.split_at_mut(index_len);

    let mut records = &mut *index_bytes;
    for index in indexes {
        let width = 8 * index.fields.len();
        let (record, rest) = records.split_at_mut(HEADER + width);
        records = rest;
        let estimate = estimates.get(&index.name);
        record[0] = u8::from(index.unique) | (u8::from(index.is_vector()) << 1)
            | (u8::from(estimate.is_some()) << 2);
        record[1..9].copy_from_slice(&estimate.copied().unwrap_or(0).to_le_bytes());
        record[9..HEADER].copy_from_slice(&(width as u64).to_le_bytes());
        for (field, slot) in index.fields.iter().zip(record[HEADER..].chunks_exact_mut(8)) {
            slot.copy_from_slice(&field_id(conditions, &field.name).to_le_bytes());
        }
    }
    for (condition, slot) in conditions.iter().zip(condition_bytes.chunks_exact_mut(CONDITION)) {
        slot[..8].copy_from_slice(&field_id(conditions, &condition.field_name).to_le_bytes());
        slot[8] = op_tag(condition.op);
        slot[9] = condition.array_op.map_or(0, op_tag);
    }

    let mut selected = 0;
    let mut wide = 0;
    // Both views borrow the same batch for the entire call.
    let valid = unsafe {
        vive_rank_select(
            index_bytes.as_ptr(), index_bytes.len(),
            condition_bytes.as_ptr(), condition_bytes.len(),
            &mut selected, &mut wide,
        )
    };
    assert!(valid, "invalid packed index selector input");
    if wide != 0 {
        // The first overflowing operation in any covered prefix is 10 - 11.
        // Use this crate's arithmetic settings, including -C overflow-checks.
        let _ = 10u32 - std::hint::black_box(11u32);
    }
    selected.checked_sub(1).map(|ordinal| ordinal as usize)
}
