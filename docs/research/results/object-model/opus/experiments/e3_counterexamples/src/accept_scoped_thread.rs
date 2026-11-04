// Control: the same borrow is accepted when the scope bounds the thread's lifetime.
fn main() { let local = 5u64; let r = &local; let v = std::thread::scope(|s| s.spawn(move || *r + 1).join().unwrap()); println!("scoped={}", v); }
