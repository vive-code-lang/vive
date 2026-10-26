type Export = unsafe extern "C" fn(*const u64, usize, *mut u64) -> bool;

#[link(name = "vive_query", kind = "static")]
unsafe extern "C" {
    fn vive_limit_action(words: *const u64, count: usize, output: *mut u64) -> bool;
    fn vive_backward_next(words: *const u64, count: usize, output: *mut u64) -> bool;
}

fn call(export: Export, words: &[u64], scalar: impl FnOnce() -> (bool, u64)) -> (bool, u64) {
    let mut output = 0;
    // The checked export borrows the slice for this call and initializes output on success.
    if unsafe { export(words.as_ptr(), words.len(), &mut output) } {
        (true, output)
    } else {
        scalar()
    }
}

pub(super) mod limit {
    #[allow(unused_mut)]
    mod scalar { include!("vive_limit_action_scalar.rs"); }
    pub use scalar::Host;

    pub fn evaluate<H: Host>(bounded: u64, limit: u64, offset: u64, row: u64, returned: u64) -> (bool, u64) {
        super::call(super::vive_limit_action, &[bounded, limit, offset, row, returned], || {
            scalar::evaluate::<H>(bounded, limit, offset, row, returned)
        })
    }
}

pub(super) mod backward_next {
    #[allow(unused_mut)]
    mod scalar { include!("vive_cursor_backward_next_scalar.rs"); }
    pub use scalar::Host;

    pub fn evaluate<H: Host>(populated: u64, state: u64, indexed: u64, count: u64) -> (bool, u64) {
        super::call(super::vive_backward_next, &[populated, state, indexed, count], || {
            scalar::evaluate::<H>(populated, state, indexed, count)
        })
    }
}
