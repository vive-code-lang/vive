use std::cmp::Ordering;

#[repr(C)]
struct Resident { rank: u64, id: u64, payload: Box<[u64; 2]> }
impl PartialEq for Resident { fn eq(&self, other: &Self) -> bool { self.rank == other.rank } }
impl Eq for Resident {}
impl PartialOrd for Resident { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl Ord for Resident { fn cmp(&self, other: &Self) -> Ordering { self.rank.cmp(&other.rank) } }
extern "C" {
    fn rank_clock_start();
    fn rank_clock_stop();
    fn natural_read_id(id: u64) -> bool;
}

#[no_mangle]
pub unsafe extern "C" fn rust_natural(n: u64, cut: u64, side: u64, shape: u64, op: u64, rank: u64, out: *mut u64) -> bool {
    let mut data: Vec<_> = (0..n).map(|i| {
        let id = i + 1;
        let key = match shape { 0 => i, 1 => n-i, 2 => (i*11939+17)%23, 3 => 1, _ => i.min(n-i) };
        Resident { rank: key, id, payload: Box::new([id, id^90]) }
    }).collect();
    let original: Vec<_> = data.iter().map(|r| r.payload.as_ptr()).collect();
    if cut > n { return false; }
    rank_clock_start();
    let (left,right) = data.split_at_mut(cut as usize);
    let child = if side == 0 { left } else { right };
    match op {
        5 => child.sort(),
        6 => child.sort_unstable(),
        7 => { child.select_nth_unstable(rank as usize); },
        _ => unreachable!(),
    }
    rank_clock_stop();
    let mut digest = 8u64;
    for resident in data.iter().rev() {
        let id = resident.id;
        assert_eq!(resident.payload.as_ptr(), original[(id-1) as usize]);
        assert_eq!(*resident.payload,[id,id^90]);
        natural_read_id(id);
        digest = digest.wrapping_mul(33).wrapping_add(id);
    }
    *out = digest;
    true
}
