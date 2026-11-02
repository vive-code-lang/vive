use std::cmp::Ordering;
use std::collections::BinaryHeap;

#[derive(Eq, PartialEq)]
struct Ranked { bits: u64, id: u64 }
impl Ord for Ranked {
    fn cmp(&self, other: &Self) -> Ordering {
        f64::from_bits(self.bits).total_cmp(&f64::from_bits(other.bits)).then(self.id.cmp(&other.id))
    }
}
impl PartialOrd for Ranked { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }

#[no_mangle]
pub unsafe extern "C" fn rust_flat_rank(input: *const u8, size: usize, out: *mut u8, out_size: usize,
                                        limit: usize, composed: u64, retained: &mut u64) -> bool {
    let data = std::slice::from_raw_parts(input, size);
    let output = std::slice::from_raw_parts_mut(out, out_size);
    let mut heap = BinaryHeap::with_capacity(limit + usize::from(composed != 0));
    for row in data.chunks_exact(16) {
        let item = Ranked { id: u64::from_le_bytes(row[..8].try_into().unwrap()),
                            bits: u64::from_le_bytes(row[8..].try_into().unwrap()) };
        if composed == 0 && heap.len() >= limit {
            if let Some(mut worst) = heap.peek_mut() { if item <= *worst { *worst = item; } }
        } else {
            heap.push(item);
            if heap.len() > limit { heap.pop(); }
        }
    }
    *retained = heap.len() as u64;
    if output.len() < heap.len() * 16 { return false; }
    for row in output[..heap.len() * 16].chunks_exact_mut(16).rev() {
        let item = heap.pop().unwrap();
        row[..8].copy_from_slice(&item.id.to_le_bytes()); row[8..].copy_from_slice(&item.bits.to_le_bytes());
    }
    true
}
