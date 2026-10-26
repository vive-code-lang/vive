mod generated;

use std::{hint::black_box, slice, time::Instant};

const SALT: u64 = 0x9e37_79b9_7f4a_7c15;

fn update(i: usize, word: &mut u64) {
    *word = word.wrapping_add(SALT ^ i as u64);
}

type Kernel = unsafe extern "C" fn(*mut u64, usize);

#[inline(never)]
#[no_mangle]
unsafe extern "C" fn vive_update(data: *mut u64, len: usize) {
    generated::for_each_parallel(slice::from_raw_parts_mut(data, len), update);
}

#[inline(never)]
#[no_mangle]
unsafe extern "C" fn rust_update(data: *mut u64, len: usize) {
    for (i, word) in slice::from_raw_parts_mut(data, len).iter_mut().enumerate() {
        update(i, word);
    }
}

extern "C" {
    fn cpp_update(data: *mut u64, len: usize);
}

fn sample(kernel: Kernel, n: usize, calls: u64) -> u128 {
    let initial = |i: usize| u64::MAX - 3 * i as u64;
    let mut slots: Vec<_> = (0..n).map(initial).collect();
    let kernel = black_box(kernel);
    let start = Instant::now();
    for _ in 0..calls {
        unsafe { kernel(slots.as_mut_ptr(), n) };
    }
    let elapsed = start.elapsed().as_nanos();
    for (i, &word) in slots.iter().enumerate() {
        let expected = initial(i).wrapping_add(calls.wrapping_mul(SALT ^ i as u64));
        assert_eq!(word, expected);
    }
    elapsed
}

fn main() {
    let methods: [(&str, Kernel); 3] =
        [("vive", vive_update), ("rust-serial", rust_update), ("cpp-serial", cpp_update)];
    for n in [0, 16, 256, 4095] {
        let calls = (4_194_304 / n.max(1) as u64).min(131_072);
        for (_, f) in methods {
            sample(f, n, calls);
        }
        // Each method runs in each position twice across the six permutations.
        for (trial, order) in [[0,1,2], [1,2,0], [2,0,1], [0,2,1], [2,1,0], [1,0,2]]
            .into_iter().enumerate()
        {
            for method in order {
                let (name, f) = methods[method];
                let ns = sample(f, n, calls);
                println!("{n},{trial},{name},{calls},{ns}");
            }
        }
    }
}
