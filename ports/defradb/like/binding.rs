#[allow(unused_mut)]
mod generated {
    include!("vive_like_generated.rs");
}

pub fn like_pattern_match(text: &str, pattern: &str) -> bool {
    // The Vive procedure returns ok for both a match and a mismatch.
    generated::evaluate(text.as_bytes(), pattern.as_bytes()).1
}
