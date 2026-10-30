fn read<I, F>(cursor: &mut I, op: u8, observe: &F) -> u64
where I: ExactSizeIterator + DoubleEndedIterator, F: Fn(I::Item) -> (u64,u64) {
    let item = if op & 1 == 0 { cursor.next() } else { cursor.next_back() };
    let value = item.map_or(0, |item| {
        let (key, value) = observe(item);
        (1 << 63) | (value << 32) | (key << 16)
    });
    let remaining = cursor.len();
    debug_assert_eq!(cursor.size_hint(), (remaining, Some(remaining)));
    value | remaining as u64
}

fn replay<I, F>(mut original: I, plan: &[u8], fork: usize, clone_ok: bool, output: &mut [u8], observe: F)
where I: ExactSizeIterator + DoubleEndedIterator + Clone, F: Fn(I::Item) -> (u64,u64) {
    let (header, frames) = output.split_at_mut(8);
    header.copy_from_slice(&u64::from(clone_ok).to_le_bytes());
    let (prefix, suffix) = plan.split_at(fork);
    let mut frames = frames.chunks_exact_mut(8);
    for &op in prefix {
        frames.next().unwrap().copy_from_slice(&read(&mut original,op,&observe).to_le_bytes());
    }
    let mut copy = if clone_ok { Some(std::hint::black_box(original.clone())) } else { None };
    for (&op, frame) in suffix.iter().zip(frames) {
        let selected = if op & 2 != 0 { copy.as_mut().unwrap_or(&mut original) } else { &mut original };
        frame.copy_from_slice(&read(selected,op,&observe).to_le_bytes());
    }
}

pub fn trace(mode: u8, keys: &[u8], plan: &[u8], fork: usize, clone_ok: bool, output: &mut [u8]) {
    if mode == 1 {
        let mut set = std::collections::BTreeSet::new();
        for &key in keys { set.insert(u64::from(key)); }
        replay(set.iter(), plan, fork, clone_ok, output, |&key|(key,0));
    } else {
        let mut map = std::collections::BTreeMap::new();
        for &key in keys {
            map.insert(u64::from(key),u64::from(key^90));
        }
        match mode {
            0 => replay(map.iter(), plan, fork, clone_ok, output, |(&key,&value)|(key,value)),
            2 => replay(map.keys(), plan, fork, clone_ok, output, |&key|(key,0)),
            3 => replay(map.values(), plan, fork, clone_ok, output, |&value|(0,value)),
            _ => unreachable!(),
        }
    }
}
