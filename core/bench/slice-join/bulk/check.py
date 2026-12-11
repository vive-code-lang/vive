"""Compare exact scalar bits, independent source custody and refusal across both machines."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[3]))
from core.bench.host_oracle import check_history, packed_words, scalar_copy

issuer, out = map(Path, sys.argv[1:])
out.mkdir()
bins = issuer / ".lake/build/bin"
maximum = (1 << 64) - 1
patterns = {
    "word": [0, maximum, 1 << 63, 0x5432109876543210],
    "f32": [0x7f800001, 0xffc01234, 0x80000000, 1, 0x7f800000, 0xff800000],
    "f64": [0x7ff0000000000001, 0xfff8123456789abc, 1 << 63, 1, 0x7ff0000000000000, 0xfff0000000000000],
}

def run(argv, tape=None):
    p = subprocess.run(argv, input=tape, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError((list(map(str, argv)), p.returncode, p.stdout[-300:], p.stderr[-2400:]))
    return p.stdout

def tape(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)

summary = {}
for kind, bits in patterns.items():
    path = out / kind
    path.mkdir()
    src = path / "append.vive"
    source = (here / "case.vive.in").read_text().replace("@T@", kind)
    from_bits = {"word": "set item bits", "f32": "fp.from_bits item bits else discard", "f64": "fp.from_bits item bits"}
    src.write_text(source.replace("@FROM_BITS@", from_bits[kind])
                         .replace("@TO_BITS@", "set bits item" if kind == "word" else "fp.bits bits item"))
    checked = run([bins / "vive", "check", src]).strip()
    (path / "unit.c").write_text(run([bins / "nativeC", "export", src, "append_case", "vive_append_case"]))
    for name, flags in (("release", ["-O3"]), ("fatal", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])):
        run([os.environ["CC"], *flags, "-std=c11", "-I", issuer / "runtime", here / "native.c", path / "unit.c", "-o", path / name])
    cases, expected, refs = [], [], []
    outcomes = [0, 0, 0]
    for n, m in product((0, 1, 4, 16), (0, 1, 6, 16)):
        dest = [bits[i % len(bits)] for i in range(n)]
        backing = [bits[-1-i % len(bits)] for i in range(m)]
        points = sorted({0, 1, m // 2, m, m + 1, maximum})
        for cap, first, count in product(sorted({n, n+1, n+m}), points, points):
            valid = first <= m and count <= m - first
            flag = (1 if n + count <= cap else 0) if valid else 2
            result = dest + backing[first:first+count] if flag == 1 else dest
            code = (len(result) << 2) | flag
            outcomes[flag] += 1
            cases.append((n, cap, m, first, count, *dest, *backing))
            expected.append((code, *result, *backing))
            if n in (0, 4) and m in (0, 6) and first in (0, 1, m, maximum) and count in (0, 1, m):
                image = packed_words(result).ljust(8 * cap, b"\xff") + packed_words(backing)
                refs.append(scalar_copy("append_case", (n, cap, m, first, count), code,
                                        packed_words(dest + backing), image))
    normal = run([path / "release"], tape(cases))
    assert normal == tape(expected) and run([path / "fatal"], tape(cases)) == normal
    matched = check_history(issuer, src, path, refs)
    ref = f"{matched} exact source/destination images"
    summary[kind] = dict(cases=len(cases), capacity_refused=outcomes[0], copied=outcomes[1],
                         invalid_view=outcomes[2], reference=ref, checked=checked)
    print(kind, summary[kind], flush=True)

def operation(kind, src):
    return f"proc bad in v:buffer<{kind}> src:slice<{src}> ok = err =\n  buffer.extend_from_slice v src ?\n  return ok\nend\n"

call = "proc helper in v:buffer<word> src:slice<word> ok = err =\n  buffer.extend_from_slice v src ?\n  return ok\nend\n"
def alias(instruction):
    return ("proc bad in v:buffer<word> ok = err =\n"
            "  locals root:ref<buffer<word>> view:slice<word>\n"
            "  ref.local root v\n  slice.open view root 0 0 else bad_root\n"
            f"  {instruction} else bad_view\n  drop view\n  drop root\n  return ok\n"
            "bad_view:\n  drop view\nbad_root:\n  drop root\n  return err\nend\n")

for name, body, reason in (
    ("owner", operation("owner", "owner"), "does not permit copying"),
    ("record", "record Ticket value:word\n" + operation("Ticket", "Ticket"), "does not permit copying"),
    ("mismatch", operation("f32", "word"), "same element type"),
    ("direct-alias", alias("buffer.extend_from_slice v view"), "live read span or reference"),
    ("call-alias", call + alias("call helper v view"), "live read span or reference"),
):
    src = out / (name + ".vive")
    src.write_text(body)
    for action, argv in (("check", [bins / "vive", "check", src]), ("export", [bins / "nativeC", "export", src, "bad", "vive_invalid"])):
        p = subprocess.run(argv, text=True, capture_output=True)
        assert p.returncode == 1 and reason in p.stderr, (name, action, p.stderr)
        summary[name+"/"+action] = p.stderr.strip()
summary["issuer"] = run(["git", "-C", issuer, "rev-parse", "HEAD"]).strip()
(out / "qualification.json").write_text(json.dumps(summary, indent=2) + "\n")
