use std::{env, hint::black_box};
unsafe extern "C" {
    fn rotation_meter(active: u64) -> bool;
    fn vive_measure_pair(n:u64, a:u64, b:u64, c:u64, d:u64, nested:u64, result:*mut u64) -> bool;
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let values: Vec<usize> = args[2..].iter().map(|s| s.parse().unwrap()).collect();
    let [n, a, b, c, d, nested] = values[..] else { panic!() };
    let digest = if args[1] == "vive" {
        let mut result = 0;
        assert!(unsafe { vive_measure_pair(n as u64, a as u64, b as u64, c as u64, d as u64, nested as u64, &mut result) });
        result
    } else {
        let mut vec: Vec<_> = (0..n as u64).map(|i| i*5+11).collect();
        let data = black_box(&mut vec);
        let (first, second) = black_box((a..b, c..d));
        unsafe { rotation_meter(1); }
        let count = if nested >= 2 {
            let pair = if nested == 2 { data.split_first_mut() } else { data.split_last_mut() };
            if let Some((endpoint, rest)) = pair {
                std::slice::from_mut(endpoint).reverse();
                rest.reverse();
                2
            } else { 0 }
        } else {
            let child = if nested == 0 { &mut data[..] } else { &mut data[1..n-1] };
            if let Ok([one, two]) = child.get_disjoint_mut([first, second]) {
                one.reverse();
                two.reverse();
                2
            } else { 0 }
        };
        black_box(&*data);
        unsafe { rotation_meter(0); }
        data.iter().rev().fold(count, |h: u64,x| h.wrapping_mul(33).wrapping_add(*x))
    };
    println!("{digest}");
}
