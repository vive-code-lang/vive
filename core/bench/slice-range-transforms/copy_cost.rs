extern "C" { fn copy_clock_start(position:u64) -> bool; fn copy_clock_stop(position:u64) -> bool; }

fn one<T: Copy>(raw:&[u64], out:&mut [u64], n:usize, first:usize, count:usize,
                from:impl Fn(u64)->T, bits:impl Fn(T)->u64) {
    let mut dest: Vec<_>=raw[..n].iter().copied().map(&from).collect();
    let source: Vec<_>=raw[n..].iter().copied().map(from).collect();
    unsafe { copy_clock_start(first as u64); }
    dest[first..first+count].copy_from_slice(&source[1..1+count]);
    unsafe { copy_clock_stop(first as u64); }
    for (slot, item) in out.iter_mut().zip(dest.into_iter().chain(source)) { *slot=bits(item); }
}
#[no_mangle]
pub unsafe extern "C" fn stock_copy_worker(kind:u64,raw:*const u64,out:*mut u64,n:usize,m:usize,first:usize,count:usize) {
    let input=std::slice::from_raw_parts(raw,n+m);
    let image=std::slice::from_raw_parts_mut(out,n+m);
    match kind {
        0 => one(input,image,n,first,count,|v| v,|v| v),
        1 => one(input,image,n,first,count,|v| f32::from_bits(v as u32),|v| u64::from(v.to_bits())),
        _ => one(input,image,n,first,count,f64::from_bits,f64::to_bits),
    }
}
