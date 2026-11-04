// Expected compile error: a spawned thread may outlive the borrowed local.
fn main() { let local = 5u64; let r = &local; let h = std::thread::spawn(move || *r + 1); println!("{}", h.join().unwrap()); }
