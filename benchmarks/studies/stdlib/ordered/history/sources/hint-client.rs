
fn consume_hints<'a>(mut iter: impl Iterator<Item=&'a Key>, each: bool) -> u64 {
    fn mix_size(mut h: u64, bounds: (usize, Option<usize>)) -> u64 {
        h = mix(h, bounds.0 as u64);
        mix(h, bounds.1.unwrap() as u64)
    }
    let mut h = mix_size(7, iter.size_hint());
    while let Some(key) = iter.next() {
        h = fold(h, key);
        if each { h = mix_size(h, iter.size_hint()); }
    }
    h
}

#[no_mangle]
pub extern "C" fn run_hint_client(n: u64, mode: u64, out: &mut u64) -> bool {
    let scenario = (mode % 20) / 4;
    let each = mode >= 20;
    let (na,nb,a0,b0,sa,sb) = match scenario {
        0 => (n,n,0,1,2,2), 1 => (n,n,0,0,2,2),
        2 => (n,n.div_ceil(32),0,2,2,64), 3 => (n.div_ceil(32),n,2,0,64,2),
        _ => (n,n,0,n.wrapping_sub(1).wrapping_mul(2),2,2)
    };
    let left = build(na,a0,sa,1,true);
    let right = build(nb,b0,sb,2,false);
    *out = match mode % 4 {
        0 => consume_hints(left.union(&right),each),
        1 => consume_hints(left.intersection(&right),each),
        2 => consume_hints(left.difference(&right),each),
        _ => consume_hints(left.symmetric_difference(&right),each)
    };
    for key in right { drop(key.payload); }
    for key in left { drop(key.payload); }
    true
}
