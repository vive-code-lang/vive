// Compiled inside the qualified observer module so all arms use its actual
// inputs, host accessors and public Rust binding.
pub fn clock() {
    let tape: Vec<_> = (0..36).map(input).collect();
    let start = std::time::Instant::now();
    let mut witness = 0u64;
    for _ in 0..40_000 {
        for (order, index) in &tape {
            if let Some((tag, value)) = checked_evaluate(
                std::hint::black_box(order), std::hint::black_box(index),
            ) {
                witness = witness.wrapping_add((tag << 8) + value);
            }
        }
    }
    println!("{} {}", start.elapsed().as_nanos(), witness);
}
