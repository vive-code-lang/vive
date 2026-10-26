use super::{like_pattern_match, pinned_like_pattern_match};

fn compare(text: &str, pattern: &str) -> bool {
    let actual = like_pattern_match(text, pattern);
    assert_eq!(
        actual,
        pinned_like_pattern_match(text, pattern),
        "text {text:?}, pattern {pattern:?}"
    );
    actual
}

#[test]
fn exhaustive_against_pinned_rust() {
    // Include '%' in the text alphabet too. A literal text percent can match
    // a wildcard of any width, including the zero-width choices around it.
    let mut inputs = vec![String::new()];
    let mut start = 0;
    for _ in 0..4 {
        let end = inputs.len();
        for index in start..end {
            for symbol in ['a', 'b', '%', '_', 'é'] {
                let mut s = inputs[index].clone();
                s.push(symbol);
                inputs.push(s);
            }
        }
        start = end;
    }
    for text in &inputs {
        for pattern in &inputs {
            compare(text, pattern);
        }
    }
}

#[test]
fn boundaries_and_backtracking() {
    for (text, pattern, expected) in [
        ("", "%%%", true),
        ("", "%_", false),
        ("xyz", "%", true),
        ("aba", "aba%aba", false),
        ("abc", "a%b%c", true),
        ("abc", "a%c", true),
        ("résumé", "r%é", true),
        ("e\u{301}", "é", false),
        ("東😀京", "%😀%", true),
        ("xyz", "x_z", false),
        ("[a].*?", "[a].*?", true),
        ("\\suffix", "\\%", true),
        ("a\0z", "%\0z", true),
        ("abababa", "%aba%aba", true),
        ("ababa", "%aba%aba", false),
        ("abcXXabcY", "%abcY", true),
        ("abcXXabcY!", "%abcY", false),
    ] {
        assert_eq!(compare(text, pattern), expected, "text {text:?}, pattern {pattern:?}");
    }

    let prefix = "a".repeat(512);
    let text = format!("{prefix}b");
    assert!(compare(&text, &format!("%{}b", "a".repeat(256))));
    assert!(!compare(&text, &format!("%{}c", "a".repeat(256))));
}
