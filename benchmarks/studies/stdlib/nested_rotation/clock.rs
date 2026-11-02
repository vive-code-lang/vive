// Compile the original Rust client against a wall-clock marker and validate every returned digest.
mod measured {
    include!(env!("VIVE_ROTATION_CLIENT"));
    pub(super) fn one_call() { main(); }
}

unsafe extern "C" {
    fn slice_clock_elapsed(reset: u64, value: *mut u64) -> bool;
}

fn main() {
    let calls: usize = std::env::args().nth(7).unwrap().parse().unwrap();
    measured::one_call();
    let mut elapsed = 0;
    assert!(unsafe { slice_clock_elapsed(1, &mut elapsed) });
    for _ in 0..calls { measured::one_call(); }
    assert!(unsafe { slice_clock_elapsed(0, &mut elapsed) });
    eprintln!("{elapsed}");
}
