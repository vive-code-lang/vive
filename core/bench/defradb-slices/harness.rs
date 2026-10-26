#![allow(dead_code)] // The rest of the upstream K-means module is compiled alongside assign.

use serde_json::json;
use std::{hint::black_box, time::Instant};

macro_rules! expose_to_driver {
    () => {
        pub(super) fn assignments(sample: &[f32], centers: &Centroids, out: &mut [usize]) {
            assign(sample, centers.dimensions, centers, out);
        }

        pub(super) fn mark_visits(slots: &mut [Vec<usize>]) {
            for_each_parallel(slots, |i, visited| visited.push(i));
        }
    };
}
mod generated;
mod original;
mod substituted;

struct Fixture {
    sample: Vec<f32>,
    original: original::Centroids,
    substituted: substituted::Centroids,
}

impl Fixture {
    // Small integer coordinates make all the f32 scores exact. This lets an
    // independent squared-distance oracle check ties and every output index.
    fn new(n: usize, dim: usize, k: usize, all_tied: bool) -> Self {
        let coordinate = |c: usize, d: usize| (c * 4 + d % 3) as f32;
        let centers: Vec<_> = (0..k * dim)
            .map(|i| coordinate(if all_tied { 0 } else { i / dim }, i % dim))
            .collect();
        let sample = (0..n * dim)
            .map(|i| {
                let p = i / dim;
                coordinate((p * 7) % k, i % dim) + (p % 4) as f32 - 1.0
            })
            .collect();
        Self {
            sample,
            original: original::Centroids { k, dimensions: dim, values: centers.clone() },
            substituted: substituted::Centroids { k, dimensions: dim, values: centers },
        }
    }

    fn expected(&self) -> Vec<usize> {
        let dim = self.original.dimensions;
        self.sample.chunks_exact(dim).map(|p| {
            let mut winner = 0;
            let mut best = f64::INFINITY;
            for (index, center) in self.original.values.chunks_exact(dim).enumerate() {
                let distance = p.iter().zip(center).map(|(&x, &y)| (f64::from(x) - f64::from(y)).powi(2)).sum();
                if distance < best {
                    best = distance;
                    winner = index;
                }
            }
            winner
        }).collect()
    }

    fn check(&self) {
        let expected = self.expected();
        let mut output = vec![usize::MAX; expected.len()];
        original::assignments(&self.sample, &self.original, &mut output);
        assert_eq!(output, expected, "original assignment");
        output.fill(usize::MAX);
        substituted::assignments(&self.sample, &self.substituted, &mut output);
        assert_eq!(output, expected, "substituted assignment");
    }
}

fn validate() {
    let lengths = [0, 1, 2, 19, 4095, 4096, 4097, 8201];
    let mut cases = 0;
    for n in lengths {
        for run in [original::mark_visits, substituted::mark_visits] {
            let mut slots = vec![vec![]; n];
            run(&mut slots);
            assert!(slots.iter().enumerate().all(|(i, visits)| visits.as_slice() == [i]));
        }
        for (dim, k, all_tied) in [(1, 4, false), (16, 3, true), (17, 8, false)] {
            Fixture::new(n, dim, k, all_tied).check();
            cases += 1;
        }
    }
    // train also uses the helper when seeding and reseeding. Preserve the
    // centroid bits, iteration count and inertia of a complete upstream fit.
    let train_lengths = [0, 31, 4097];
    for n in train_lengths {
        let data = Fixture::new(n, 17, 4, false);
        let (a, x) = original::train(&data.sample, 17, 4, 4, 37);
        let (b, y) = substituted::train(&data.sample, 17, 4, 4, 37);
        assert_eq!((a.k, a.dimensions, a.values.len()), (b.k, b.dimensions, b.values.len()));
        assert!(a.values.iter().zip(&b.values).all(|(a, b)| a.to_bits() == b.to_bits()));
        assert_eq!((x.k, x.iterations, x.inertia.to_bits()), (y.k, y.iterations, y.inertia.to_bits()));
    }
    println!("{}", json!({
        "threads": std::thread::available_parallelism().map_or(1, usize::from),
        "slot_visit_lengths": lengths, "assign_cases": cases, "train_lengths": train_lengths
    }));
}

fn sample(iterations: u32, mut assign: impl FnMut()) -> u128 {
    let start = Instant::now();
    for _ in 0..iterations {
        assign();
    }
    start.elapsed().as_nanos()
}

fn benchmark() {
    for (n, dim, k) in [(256, 17, 4), (4095, 17, 8), (4096, 17, 8), (4097, 17, 8), (16385, 32, 8)] {
        let data = Fixture::new(n, dim, k, false);
        data.check();
        let mut out = vec![0; n];
        let iterations = 32;
        for repeat in 0..6 {
            for turn in 0..2 {
                let (method, ns) = if (repeat + turn) % 2 == 0 {
                    ("rust", sample(iterations, || {
                        original::assignments(black_box(&data.sample), black_box(&data.original), black_box(&mut out));
                        black_box(&out);
                    }))
                } else {
                    ("vive", sample(iterations, || {
                        substituted::assignments(black_box(&data.sample), black_box(&data.substituted), black_box(&mut out));
                        black_box(&out);
                    }))
                };
                println!("{}", json!({
                    "points": n, "dimensions": dim, "centroids": k, "method": method,
                    "repeat": repeat, "order": turn, "iterations": iterations, "elapsed_ns": ns
                }));
            }
        }
    }
}

fn main() {
    validate();
    if std::env::args().nth(1).as_deref() == Some("--bench") {
        benchmark();
    }
}
