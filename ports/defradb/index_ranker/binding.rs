// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::collections::HashMap;

use crate::mapper::FilterOp;
use schema::IndexDescription;

use super::{FieldCondition, IndexEstimates};

#[link(name = "vive_query", kind = "static")]
unsafe extern "C" {
    fn vive_rank_select(
        indexes: *const u8, indexes_len: usize,
        conditions: *const u8, conditions_len: usize,
        estimates: *const u8, estimates_len: usize,
        selected: *mut u64, wide: *mut u64,
    ) -> bool;
}

// Identities are local to one batch. They preserve exact Rust string equality
// without exposing String, Vec, NormalValue, or Rust enum layout to C.
fn name_id<'a>(names: &mut HashMap<&'a str, u64>, name: &'a str) -> u64 {
    let next = names.len() as u64;
    *names.entry(name).or_insert(next)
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

pub(super) fn select(
    indexes: &[IndexDescription],
    conditions: &[FieldCondition],
    estimates: &IndexEstimates,
) -> Option<usize> {
    let mut names = HashMap::new();
    let mut index_bytes = Vec::new();
    for index in indexes {
        index_bytes.push(u8::from(index.unique) | (u8::from(index.is_vector()) << 1));
        index_bytes.extend(name_id(&mut names, &index.name).to_le_bytes());
        index_bytes.extend(((index.fields.len() as u64) * 8).to_le_bytes());
        for field in &index.fields {
            index_bytes.extend(name_id(&mut names, &field.name).to_le_bytes());
        }
    }
    let mut condition_bytes = Vec::with_capacity(conditions.len() * 10);
    for condition in conditions {
        condition_bytes.extend(name_id(&mut names, &condition.field_name).to_le_bytes());
        condition_bytes.push(op_tag(condition.op));
        condition_bytes.push(condition.array_op.map_or(0, op_tag));
    }
    let mut estimate_bytes = Vec::with_capacity(estimates.len() * 16);
    for (name, count) in estimates {
        estimate_bytes.extend(name_id(&mut names, name).to_le_bytes());
        estimate_bytes.extend(count.to_le_bytes());
    }

    let mut selected = 0;
    let mut wide = 0;
    // The three borrowed byte views are immutable for the entire call.
    let valid = unsafe {
        vive_rank_select(
            index_bytes.as_ptr(), index_bytes.len(),
            condition_bytes.as_ptr(), condition_bytes.len(),
            estimate_bytes.as_ptr(), estimate_bytes.len(),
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
