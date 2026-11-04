// Expected compile error: shared and exclusive borrow of the same place in one call.
fn write_then_read(a: &u64, out: &mut u64) -> u64 { *out = 7; *a }
fn main() { let mut x = 1u64; println!("{}", write_then_read(&x, &mut x)); }
