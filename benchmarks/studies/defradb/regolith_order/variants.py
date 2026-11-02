"""Original source controls derived from the checked byte-order exports."""
from pathlib import Path

SOURCE = Path(__file__).with_name("source")


def external_order(held):
    start = held.index("  uint64_t s3;")
    end = held.index("\n}\n\nbool vive_cmp", start)
    body = ("  extern uint64_t order(const uint8_t *, size_t, const uint8_t *, size_t);\n"
            "  *a2 = order(a0->data,a0->len,a1->data,a1->len); return true;")
    return held[:start] + body + held[end:]


def small_c(tail):
    helper = (SOURCE / "short-order.h").read_text().replace(
        "    if (n >= 8) {", "    if (n > 16) return (memcmp)(a, b, n);\n    if (n >= 8) {", 1)
    return tail.replace("#include <string.h>", "#include <string.h>\n#define SHORT_LIMIT 16\n" + helper).replace(
        "int order = (memcmp)(x, y, n);", "int order = vv_screen_order(x, y, n);")


def small_rust(tail, style):
    pieces = ["#[inline]\nfn short_order(left:&[u8],right:&[u8])->core::cmp::Ordering {",
              "let n=left.len();", "if n>16 { return left.cmp(right); }"]
    for width in (8, 4, 2):
        if style == "word":
            kind = f"u{width * 8}"
            front = f"{kind}::from_be_bytes(left[..{width}].try_into().unwrap()).cmp(&{kind}::from_be_bytes(right[..{width}].try_into().unwrap()))"
            back = f"{kind}::from_be_bytes(left[n-{width}..].try_into().unwrap()).cmp(&{kind}::from_be_bytes(right[n-{width}..].try_into().unwrap()))"
        elif style == "slice":
            front = f"left[..{width}].cmp(&right[..{width}])"
            back = f"left[n-{width}..].cmp(&right[n-{width}..])"
        else:
            front = f"left.first_chunk::<{width}>().cmp(&right.first_chunk::<{width}>())"
            back = f"left.last_chunk::<{width}>().cmp(&right.last_chunk::<{width}>())"
        pieces.append(f'if n>={width} {{ let head={front}; if head!=core::cmp::Ordering::Equal || n=={width} {{return head;}} return {back}; }}')
    pieces.extend(["left.first().cmp(&right.first())", "}"])
    return "\n".join(pieces) + "\n" + tail.replace("match left.cmp(right)", "match short_order(left,right)")


def timed_crate(client):
    """Read the clock outside the same named complete-key call."""
    return client.replace(
        b"else { measured_original_pairs(&pairs,&mut outputs); }",
        b"""else {
                let start = std::time::Instant::now();
                measured_original_pairs(&pairs,&mut outputs);
                eprintln!("clock_ns {}", start.elapsed().as_nanos());
            }""",
    )


def timed_frame(client):
    """Replace only the original prepared C caller's two counter gates."""
    return (client.replace("#include <valgrind/callgrind.h>", "void key_start(void);\nvoid key_stop(void);")
            .replace("CALLGRIND_ZERO_STATS;CALLGRIND_START_INSTRUMENTATION", "key_start()")
            .replace("CALLGRIND_STOP_INSTRUMENTATION", "key_stop()"))


def fallible_loads(before, after, width):
    """Restore one of the two proven-load forms in the frozen safe Rust export."""
    marker = f"first_chunk::<{width}>()".encode()
    return b"".join(old if marker in old and old != new else new
                    for old, new in zip(before.splitlines(keepends=True), after.splitlines(keepends=True), strict=True))
