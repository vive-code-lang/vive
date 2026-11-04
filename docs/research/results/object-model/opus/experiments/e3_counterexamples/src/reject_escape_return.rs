// Expected compile error: a borrow of a local escapes through the result.
fn leak() -> &'static u64 { let local = 5u64; &local }
fn main() { println!("{}", leak()); }
