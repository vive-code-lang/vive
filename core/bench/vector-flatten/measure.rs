use std::{env, hint::black_box};
unsafe extern "C" {
    fn rotation_meter(active:u64) -> bool;
    fn vive_measure_flatten(width:u64,n:u64,result:*mut u64) -> bool;
}

fn measured<const N: usize>(count: usize) -> u64 {
    let mut rows: Vec<[u64;N]> = Vec::with_capacity(count);
    for i in 0..count {
        rows.push(std::array::from_fn(|j| ((i*N+j)*5+11) as u64));
    }
    let rows = black_box(rows);
    unsafe { rotation_meter(1); }
    let flat = rows.into_flattened();
    let (len,cap) = black_box((flat.len(),flat.capacity()));
    unsafe { rotation_meter(0); }
    flat.iter().rev().fold((len+cap) as u64, |h,v|h.wrapping_mul(33).wrapping_add(*v))
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let width:usize = args[2].parse().unwrap();
    let count:usize = args[3].parse().unwrap();
    let value = if args[1]=="vive" {
        let mut value=0;
        assert!(unsafe { vive_measure_flatten(width as u64,count as u64,&mut value) });
        value
    } else {
        match width {
            0 => measured::<0>(count),
            1 => measured::<1>(count),
            3 => measured::<3>(count),
            8 => measured::<8>(count),
            _ => unreachable!(),
        }
    };
    println!("{value}");
}
