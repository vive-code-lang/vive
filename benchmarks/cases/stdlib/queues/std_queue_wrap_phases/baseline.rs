include!("controls.rs");
include!("region.rs");

extern "C" { fn wrap_words_mark(phase: u64, boundary: u64) -> bool; }

#[no_mangle]
pub extern "C" fn run_wrap_words_phase(n: u64, mode: u64, phase: u64, out: &mut u64) -> bool {
    wrap_words(n, mode, out, |boundary| unsafe { wrap_words_mark(phase, boundary); })
}
