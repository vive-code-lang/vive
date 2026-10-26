struct Record {
    tag: u64,
    payload: Box<[u64]>,
}

#[no_mangle]
pub extern "C" fn run_owned_vector(n: u64, reserved: u64, result: &mut u64) -> bool {
    let mut records = Vec::with_capacity(if reserved != 0 { n.max(4) as usize } else { 4 });
    for i in 0..n {
        let payload = Box::new([i ^ 90, i.wrapping_add(17)]);
        records.push(Record { tag: i, payload });
    }
    let mut digest = 0u64;
    for _ in 0..n / 2 {
        let record = records.pop().unwrap();
        for word in [record.tag, record.payload[0], record.payload[1]] {
            digest = digest.wrapping_mul(33).wrapping_add(word);
        }
    }
    *result = digest;
    true
}
