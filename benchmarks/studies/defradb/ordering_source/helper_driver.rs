use mapper::{OrderCondition, OrderDirection};
use std::hint::black_box;
use std::time::Instant;

struct Case {
    name: &'static str,
    width: usize,
    order: OrderBy,
    index: IndexDescription,
    expected: (bool, bool),
}

#[derive(Clone, Copy)]
enum Algorithm {
    Original,
    EarlyReject,
    Generated,
}

impl Algorithm {
    fn name(self) -> &'static str {
        match self {
            Self::Original => "original",
            Self::EarlyReject => "early-reject",
            Self::Generated => "generated-hostleaf",
        }
    }
}

fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for width in [2, 16] {
        for name in ["forward", "reverse", "reject-first-field", "reject-last-field", "reject-last-direction"] {
            let mut index = IndexDescription::new("target");
            let mut order = OrderBy::new();
            for i in 0..width {
                let field = format!("field_{i:02}");
                let descending = i % 2 == 1;
                index = index.with_field(&field, descending);
                let direction = if descending ^ (name == "reverse") {
                    OrderDirection::Desc
                } else {
                    OrderDirection::Asc
                };
                order = order.with_condition(OrderCondition::new(field, direction));
            }
            if name == "reject-first-field" {
                order.conditions[0].fields[0] = "other".to_string();
            }
            if name == "reject-last-field" {
                order.conditions[width - 1].fields[0] = "other".to_string();
            }
            if name == "reject-last-direction" {
                let direction = &mut order.conditions[width - 1].direction;
                *direction = match direction {
                    OrderDirection::Asc => OrderDirection::Desc,
                    OrderDirection::Desc => OrderDirection::Asc,
                };
            }
            let expected = match name {
                "forward" => (true, false),
                "reverse" => (true, true),
                _ => (false, false),
            };
            cases.push(Case { name, width, order, index, expected });
        }
    }
    cases
}

fn verify(cases: &[Case]) {
    for case in cases {
        for actual in [
            ordering_probe_original(black_box(&case.order), black_box(&case.index)),
            ordering_probe_early_reject(black_box(&case.order), black_box(&case.index)),
            ordering_probe_generated(black_box(&case.order), black_box(&case.index)),
        ] {
            assert_eq!(black_box(actual), case.expected, "{} width {}", case.name, case.width);
        }
    }
}

// Each specialization calls its helper directly; algorithm dispatch is outside
// the measured loop, and all input construction is done before these calls.
macro_rules! sampler {
    ($name:ident, $helper:path) => {
        fn $name(case: &Case, iterations: usize) -> (u128, u64) {
            let mut checksum = 0_u64;
            let start = Instant::now();
            for _ in 0..iterations {
                let actual = black_box($helper(black_box(&case.order), black_box(&case.index)));
                checksum = checksum.wrapping_add((u64::from(actual.0) << 1) | u64::from(actual.1));
            }
            (start.elapsed().as_nanos(), black_box(checksum))
        }
    };
}

sampler!(sample_original, ordering_probe_original);
sampler!(sample_early_reject, ordering_probe_early_reject);
sampler!(sample_generated, ordering_probe_generated);

fn sample(algorithm: Algorithm, case: &Case, iterations: usize) -> (u128, u64) {
    match algorithm {
        Algorithm::Original => sample_original(case, iterations),
        Algorithm::EarlyReject => sample_early_reject(case, iterations),
        Algorithm::Generated => sample_generated(case, iterations),
    }
}

fn main() {
    let mut timing = false;
    let mut iterations = 200_000_usize;
    let mut repeats = 5_usize;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--time" => timing = true,
            "--verify" => {}
            "--iterations" => iterations = args.next().expect("iterations").parse().unwrap(),
            "--repeats" => repeats = args.next().expect("repeats").parse().unwrap(),
            "--help" => {
                println!("ordering_codegen_probe [--verify] [--time --iterations 200000 --repeats 5]");
                return;
            }
            _ => panic!("unknown argument: {arg}"),
        }
    }
    let cases = cases();
    verify(&cases);
    if !timing {
        println!("{{\"verified_cases\":{},\"algorithms\":3,\"timed\":false}}", cases.len());
        return;
    }

    let algorithms = [Algorithm::Original, Algorithm::EarlyReject, Algorithm::Generated];
    for repeat in 0..repeats {
        for offset in 0..cases.len() {
            let case = &cases[(offset + repeat) % cases.len()];
            for algorithm_offset in 0..algorithms.len() {
                let algorithm = algorithms[(algorithm_offset + repeat) % algorithms.len()];
                let (elapsed_ns, checksum) = sample(algorithm, case, iterations);
                let expected = ((u64::from(case.expected.0) << 1) | u64::from(case.expected.1))
                    .wrapping_mul(iterations as u64);
                assert_eq!(checksum, expected);
                println!("{{\"scope\":\"same-binary-helper-only\",\"algorithm\":\"{}\",\"case\":\"{}\",\"width\":{},\"repeat\":{},\"iterations\":{},\"elapsed_ns\":{},\"checksum\":{}}}",
                    algorithm.name(), case.name, case.width, repeat, iterations, elapsed_ns, checksum);
            }
        }
    }
}
