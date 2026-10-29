#[link(name = "vive_query", kind = "static")]
unsafe extern "C" {
    fn vive_rank_step(
        state: *mut u8, len: usize, ordinal: u64, score: u64, has_count: u64, count: u64,
    ) -> bool;
    fn vive_rank_finish(state: *const u8, len: usize, selected: *mut u64) -> bool;
}

pub(super) struct IndexRanker {
    state: [u8; 48],
}

impl IndexRanker {
    pub(super) fn new() -> Self {
        Self { state: [0; 48] }
    }

    pub(super) fn observe(&mut self, index: usize, score: u32, count: Option<u64>) {
        // The fixed-size frame satisfies the complete checked write span.
        unsafe {
            vive_rank_step(
                self.state.as_mut_ptr(), self.state.len(), index as u64, u64::from(score),
                u64::from(count.is_some()), count.unwrap_or(0),
            );
        }
    }

    pub(super) fn finish(self) -> Option<usize> {
        let mut selected = 0;
        // A successful result initializes the selected ordinal.
        unsafe { vive_rank_finish(self.state.as_ptr(), self.state.len(), &mut selected) }
            .then_some(selected as usize)
    }
}
