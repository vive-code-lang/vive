mod array_queue;
mod utils;
mod regolith { pub mod sync { pub use crate::array_queue::ArrayQueue; } }
mod cutoff_first;
mod generated;
mod original;
mod substituted;

fn main() {
    let calls: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let orders = [[0,1,2], [1,2,0], [2,0,1], [2,1,0], [1,0,2], [0,2,1]];
    for (n, dim, k) in [(256,17,4), (4095,17,8), (4096,17,8), (4097,17,8), (16385,32,8)] {
        let data = Fixture::new(n, dim, k, false);
        data.check();
        Fixture::new(n, dim, k, true).check();
        let expected = data.expected();
        let mut output = vec![usize::MAX; n];
        for (order, methods) in orders.iter().enumerate() {
            for &method in methods {
                let start = std::time::Instant::now();
                for _ in 0..calls {
                    let points = std::hint::black_box(&data.sample);
                    let slots = std::hint::black_box(&mut output);
                    match method {
                        0 => original::assignments(points, std::hint::black_box(&data.original), slots),
                        1 => cutoff_first::assignments(points, std::hint::black_box(&data.cutoff_first), slots),
                        _ => substituted::assignments(points, std::hint::black_box(&data.substituted), slots),
                    }
                    std::hint::black_box(&output);
                }
                let elapsed = start.elapsed().as_nanos();
                assert_eq!(output, expected);
                let arm = ["rust", "rust-cutoff-first", "vive"][method];
                println!("{n},{dim},{k},{order},{arm},{elapsed}");
            }
        }
    }
}
