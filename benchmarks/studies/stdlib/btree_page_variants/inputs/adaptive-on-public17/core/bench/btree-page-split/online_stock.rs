use std::collections::BTreeMap;
use std::io::{self, BufRead};

mod existing {
    include!("../btree-order/split_cost.rs");
    pub fn key(n: u64, order:u64, i:u64) -> u64 {
        if order!=3 { return rank(n,order,i) }
        assert!(n.is_power_of_two());
        let mask=n-1;
        let mut x=(i^(i>>5)).wrapping_mul(73_244_475)&mask;
        x=(x^(x>>7)).wrapping_mul(295_559_667)&mask;
        2*(x^(x>>3))+1
    }
    pub fn add(h: &mut u64, k: u64) { fold(h, k) }
}
#[no_mangle] extern "C" fn tree_start() {}
#[no_mangle] extern "C" fn tree_stop() {}

fn main() {
    for row in io::stdin().lock().lines() {
        let xs: Vec<u64> = row.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [n, q, shape, _, mode] = xs[..] else { unreachable!() };
        let mut low = BTreeMap::new();
        for i in 0..n {
            let k = existing::key(n, shape, i);
            assert_eq!(low.insert(k, k + 2_000_000), None);
        }
        let mut high = low.split_off(&q);
        if mode != 0 {
            let stride = if mode == 2 { 1 } else { 3 };
            for i in (0..n).step_by(stride) {
                let k = 2*i+1;
                assert_eq!(low.remove(&k).or_else(|| high.remove(&k)), Some(k+2_000_000));
            }
            assert_eq!(low.insert(2*n+2, 76543), None);
            assert_eq!(high.insert(0, 12345), None);
            if mode == 3 {
                assert!(high.contains_key(&0));
            }
        }
        let mut digest = 7;
        for (k,v) in low { existing::add(&mut digest,k); existing::add(&mut digest,v); }
        existing::add(&mut digest,0xfeed);
        for (k,v) in high { existing::add(&mut digest,k); existing::add(&mut digest,v); }
        println!("{digest}");
    }
}
