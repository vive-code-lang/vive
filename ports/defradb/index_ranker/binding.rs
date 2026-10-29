#[link(name = "vive_query", kind = "static")]
unsafe extern "C" {
    fn vive_rank_step(
        shape_present: u64, shape_index: u64, shape_score: u64,
        count_present: u64, count_index: u64, count_score: u64, count_value: u64,
        all_counted: u64, ordinal: u64, score: u64, has_count: u64, count: u64,
        next_shape_present: *mut u64, next_shape_index: *mut u64, next_shape_score: *mut u64,
        next_count_present: *mut u64, next_count_index: *mut u64, next_count_score: *mut u64,
        next_count_value: *mut u64, next_all_counted: *mut u64,
    ) -> bool;
    fn vive_rank_finish(
        shape_present: u64, shape_index: u64, count_index: u64, all_counted: u64,
        selected: *mut u64,
    ) -> bool;
}

pub(super) struct IndexRanker {
    words: [u64; 8],
}

impl IndexRanker {
    pub(super) fn new() -> Self {
        Self { words: [0, 0, 0, 0, 0, 0, 0, 1] }
    }

    pub(super) fn observe(&mut self, index: usize, score: u32, count: Option<u64>) {
        let [sp, si, ss, cp, ci, cs, cv, ac] = self.words;
        let [next_sp, next_si, next_ss, next_cp, next_ci, next_cs, next_cv, next_ac] = &mut self.words;
        // The step takes the old words by value and initializes eight distinct outputs.
        unsafe {
            vive_rank_step(
                sp, si, ss, cp, ci, cs, cv, ac, index as u64, u64::from(score),
                u64::from(count.is_some()), count.unwrap_or(0),
                next_sp, next_si, next_ss, next_cp, next_ci, next_cs, next_cv, next_ac,
            );
        }
    }

    pub(super) fn finish(self) -> Option<usize> {
        let [sp, si, _, _, ci, _, _, ac] = self.words;
        let mut selected = 0;
        // The returned word is initialized when a candidate was selected.
        unsafe { vive_rank_finish(sp, si, ci, ac, &mut selected) }.then_some(selected as usize)
    }
}
