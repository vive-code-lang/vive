#[path="historical.rs"]
mod historical;
extern "C" { fn slice_clock_elapsed(reset:u64,result:&mut u64)->bool; }
#[no_mangle]
pub extern "C" fn vive_reverse_region(n:u64, cut:u64, both:u64, out:&mut u64)->bool {
    if n==u64::MAX { return unsafe{slice_clock_elapsed(cut,out)}; }
    #[cfg(matched_owner)] { historical::vive_reverse_boxes(n,cut,both,out) }
    #[cfg(not(matched_owner))] { historical::vive_reverse_words(n,cut,both,out) }
}
