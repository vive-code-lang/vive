struct Task { priority: u64, payload: Box<[u64]> }

#[no_mangle]
pub extern "C" fn run_priority(n: u64, mask: u64, action: u64, target: u64, out: &mut u64) -> bool {
    let mut tasks: Vec<Task> = (0..n).map(|i| Task {
        priority: (7 * i + 3) & mask, payload: Box::new([i, i ^ 90]),
    }).collect();
    if action == 1 {
        if target >= n { *out = 2; return true; }
        tasks.select_nth_unstable_by_key(target as usize, |t| t.priority);
    } else {
        tasks.sort_unstable_by_key(|t| t.priority);
    }
    let mut h = 1u64;
    if action == 2 {
        let key = Task { priority: target, payload: Box::new([99, 99 ^ 90]) };
        let lo = tasks.partition_point(|t| t.priority < key.priority);
        let hi = tasks.partition_point(|t| t.priority <= key.priority);
        let pos = tasks.partition_point(|t| t.priority < key.priority);
        h = (((lo * 257 + hi) * 257 + pos) * 2 + usize::from(tasks.get(pos).is_some_and(|t| t.priority == target))) as u64;
    }
    let mut ids = 0u64;
    while let Some(task) = tasks.pop() {
        ids += task.payload[0];
        if action != 1 || tasks.len() == target as usize { h = h.wrapping_mul(33).wrapping_add(task.priority); }
    }
    *out = h ^ ids;
    true
}
