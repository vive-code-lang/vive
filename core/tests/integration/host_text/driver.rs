// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Independent finite equality expectations. Generated candidate included only below.
mod candidate {
    include!(env!("VIVE_TEXT_EQUALITY_MODULE"));
}

struct Pair {
    left: String,
    right: String,
}

struct DefaultHost;
impl candidate::Host for DefaultHost {
    type ViveEsc_73_78_76_73_78_69_95_84_69_88_84 = Pair;
    fn inline_text_left<'call>(pair: &'call Pair) -> &'call str { &pair.left }
    fn inline_text_right<'call>(pair: &'call Pair) -> &'call str { &pair.right }
}

struct ShortHost;
impl candidate::Host for ShortHost {
    const INLINE_TEXT: bool = true;
    type ViveEsc_73_78_76_73_78_69_95_84_69_88_84 = Pair;
    fn inline_text_left<'call>(pair: &'call Pair) -> &'call str { &pair.left }
    fn inline_text_right<'call>(pair: &'call Pair) -> &'call str { &pair.right }
}

fn main() {
    assert!(!<DefaultHost as candidate::Host>::INLINE_TEXT);
    assert!(<ShortHost as candidate::Host>::INLINE_TEXT);
    let mut histories = 0usize;
    let mut check = |left: String, right: String| {
        // Expected complete byte equality is independent of candidate chunk logic.
        let expected = Some(u64::from(left.as_bytes() == right.as_bytes()));
        let pair = Pair { left, right };
        assert_eq!(candidate::evaluate::<DefaultHost>(&pair), expected);
        assert_eq!(candidate::evaluate::<ShortHost>(&pair), expected);
        histories += 1;
    };

    // Include every short branch boundary and longer fallback sizes. All ASCII
    // mismatches are valid UTF-8 and each position is independently changed.
    let lengths: Vec<usize> = (0..=40).chain([63, 64, 65, 127, 128, 129, 255, 256, 257]).collect();
    for n in lengths {
        let text = "a".repeat(n);
        check(text.clone(), text.clone());
        check(text.clone(), format!("{text}a"));
        check(format!("{text}a"), text.clone());
        for i in 0..n {
            for replacement in [b'b', 0] {
                let mut other = text.as_bytes().to_vec();
                other[i] = replacement;
                check(text.clone(), String::from_utf8(other).unwrap());
            }
        }
    }

    // Embedded zero bytes do not terminate the comparison. Whole Unicode
    // scalars keep the strings valid, including across the 16-byte boundary.
    for (left, right) in [
        ("\0", "\0"),
        ("a\0b", "a\0c"),
        ("field\0α", "field\0β"),
        ("field\0α", "field\0α"),
        ("αβγδ", "αβγζ"),
        ("αβγδ", "αβγ"),
        ("abcdefghijklmnoα", "abcdefghijklmnoβ"),
        ("abcdefghijklmnoα", "abcdefghijklmnoα"),
        ("αβγδεζηθ", "αβγδεζηι"),
        ("αβγδεζηθα", "αβγδεζηθβ"),
        ("🙂🙂🙂🙂", "🙂🙂🙂🙃"),
        ("🙂🙂🙂🙂🙂", "🙂🙂🙂🙂🙂"),
    ] {
        check(left.to_string(), right.to_string());
    }
    println!("{histories} independent complete-byte equality histories; {} policy observations", histories * 2);
}
