extern "C" { fn join_start(); fn join_stop(); }

#[no_mangle]
#[inline(never)]
fn join_work(rows: &[Vec<u64>], sep: &[u64]) -> Vec<u64> { rows.join(sep) }

#[no_mangle]
pub extern "C" fn vive_measure_join(n:usize,width:usize,gap:usize,digest:&mut u64)->bool {
    let rows: Vec<Vec<u64>> = (0..n).map(|i|(0..width).map(|j|(i*width+j+1) as u64).collect()).collect();
    let sep: Vec<u64> = (0..gap).map(|i|(n*width+i+1) as u64).collect();
    unsafe { join_start(); }
    let mut dest=join_work(&rows,&sep);
    unsafe { join_stop(); }
    let mut h=dest.len() as u64;
    while let Some(v)=dest.pop() { h=h.wrapping_mul(33)^v; }
    *digest=h;
    true
}
