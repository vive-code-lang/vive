// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;

fn word(bytes: &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?))
}

fn eligible(filters: &[u8], id: u64) -> Option<bool> {
    for condition in filters.chunks(10) {
        if word(condition)? == id && (1..13).contains(condition.get(8)?) &&
            matches!(*condition.get(9)?,0|19|20) { return Some(true) }
    }
    Some(false)
}

fn score(fields: &[u8], filters: &[u8], unique: bool, wide: &mut bool) -> Option<u32> {
    if fields.is_empty() || !eligible(filters,word(fields)?)? { return Some(0) }
    let mut value = if unique { 3u32 } else { 0 };
    for (position, field) in fields.chunks(8).enumerate() {
        let id = word(field)?;
        let (mut covered,mut eq,mut member,mut range) = (false,false,false,false);
        for condition in filters.chunks(10) {
            if word(condition)? != id { continue }
            covered = true;
            match *condition.get(8)? {
                1 => eq |= *condition.get(9)? != 21,
                7 => member = true,
                3..=6 => range = true,
                _ => {}
            }
        }
        if !covered { break }
        *wide |= position == 11;
        let bonus = 5*u32::from(eq) + 4*u32::from(member) + 3*u32::from(range);
        value = value.wrapping_add(10u32.wrapping_sub(position as u32)).wrapping_add(bonus);
    }
    Some(value)
}

fn rank(mut records: &[u8], filters: &[u8]) -> Option<(u64,u64)> {
    let (mut ordinal,mut shape_winner,mut best_shape) = (0u64,0u64,0u32);
    let mut counted = None::<(u64,u32,u64)>;
    let (mut missing,mut wide) = (false,false);
    while !records.is_empty() {
        ordinal += 1;
        let flags = *records.first()?;
        let estimate = word(records.get(1..)?)?;
        let width = usize::try_from(word(records.get(9..)?)?).ok()?;
        let (fields,rest) = records.get(17..)?.split_at_checked(width)?;
        records = rest;
        if flags & 2 != 0 { continue }
        let shape = score(fields,filters,flags&1 != 0,&mut wide)?;
        if shape == 0 { continue }
        if shape > best_shape { best_shape = shape; shape_winner = ordinal }
        if flags & 4 == 0 { missing = true }
        else if counted.is_none_or(|(count,s,_)| estimate < count || (estimate == count && shape > s)) {
            counted = Some((estimate,shape,ordinal));
        }
    }
    Some((if missing { shape_winner } else { counted.map_or(0,|(_,_,winner)| winner) },u64::from(wide)))
}

unsafe fn bytes<'a>(p: *const u8, len: usize) -> &'a [u8] {
    if len == 0 { &[] } else { std::slice::from_raw_parts(p,len) }
}

#[no_mangle]
pub unsafe extern "C" fn rust_db_rank(records: *const u8, len: usize, filters: *const u8, n: usize,
                                      selected: *mut u64, wide: *mut u64) -> bool {
    use byte_abi::{with_result,disjoint};
    if !with_result(records,len,selected) || !with_result(records,len,wide) ||
        !with_result(filters,n,selected) || !with_result(filters,n,wide) ||
        !disjoint(selected.cast(),8,wide.cast(),8) { return false }
    let Some((winner,overflow)) = rank(bytes(records,len),bytes(filters,n)) else { return false };
    *selected = winner;
    *wide = overflow;
    true
}
