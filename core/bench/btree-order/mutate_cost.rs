use std::collections::BTreeMap;

extern "C" { fn tree_start(); fn tree_stop(); }

fn visit<'a>(mut iter: impl DoubleEndedIterator<Item=&'a mut u64>, limit: u64, mixed: bool, h: &mut u64) {
    for i in 0..limit {
        let v = if mixed && i%2!=0 { iter.next_back() } else { iter.next() };
        let Some(value) = v else { break };
        *value += i+7;
        *h = h.wrapping_mul(33).wrapping_add(*value);
    }
}

fn measure(n:u64, limit:u64, mode:u64, mixed:bool, out:&mut u64) -> bool {
    let mut tree = BTreeMap::new();
    for i in 0..n {
        let key=2*if i%2==0 { i/2 } else { n-1-i/2 };
        tree.insert(key,key+11);
    }
    let mut h=7;
    unsafe { tree_start() };
    match mode {
        0 => visit(tree.iter_mut().map(|(_,v)|v),limit,mixed,&mut h),
        1 => visit(tree.values_mut(),limit,mixed,&mut h),
        _ => visit(tree.range_mut(n/2..n+n/2).map(|(_,v)|v),limit,mixed,&mut h),
    }
    unsafe { tree_stop() };
    for (k,v) in tree { h=h.wrapping_mul(33).wrapping_add(k).wrapping_mul(33).wrapping_add(v); }
    *out=h;
    true
}

#[no_mangle]
pub extern "C" fn vive_measure_forward(n:u64,limit:u64,mode:u64,out:&mut u64)->bool {
    measure(n,limit,mode,false,out)
}
#[no_mangle]
pub extern "C" fn vive_measure_mixed(n:u64,limit:u64,mode:u64,out:&mut u64)->bool {
    measure(n,limit,mode,true,out)
}
