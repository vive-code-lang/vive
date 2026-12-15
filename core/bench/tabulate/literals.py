"""Check declared literal tables in the reference interpreter and native C."""

import argparse
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
MAX = (1 << 64) - 1


def wrapper(target, name="lookup", recovery=False):
    return f"""pub proc {name} in x:word out?:word ok = out err =
  call {target} x else outside
  set out x
  return ok
outside:
  {'set out x' if recovery else 'return err'}
  {'return ok' if recovery else ''}
end
"""


def observe(bins, source, name, x, *flags):
    return json.loads(subprocess.check_output([bins / "vive", "run", source, name, str(x), *flags], text=True))


def native(bins, source, name, build):
    c = build / (name + ".c")
    symbol = "vive_literal_" + name
    c.write_bytes(subprocess.check_output([bins / "nativeC", "export", source, name, symbol]))
    lib = build / (name + ".so")
    subprocess.run([os.environ.get("CC", "clang"), "-O2", "-std=c11", "-shared", "-fPIC",
                    "-I", CORE / "runtime", c, "-o", lib], check=True)
    call = getattr(ctypes.CDLL(str(lib)), symbol)
    call.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    call.restype = ctypes.c_bool

    def run(x):
        out = ctypes.c_uint64(0xBAD5EED)
        ok = call(x, ctypes.byref(out))
        if not ok:
            assert out.value == 0xBAD5EED
        return {"status": "ok" if ok else "err", "result": out.value if ok else None}

    return run


def invalid(bins, source, text, line, reason):
    source.write_text(text)
    p = subprocess.run([bins / "vive", "check", source], capture_output=True, text=True)
    assert p.returncode and f"{source}:{line}:" in p.stderr and reason in p.stderr, p.stderr


def computed_record(bins, source, build):
    source.write_text("""codes Grade = Bronze Silver Gold
record Offer enabled:bool credits:u8 derive copy forget

pub fn offer(rank:u8):Offer
  tabulate Grade::*.len
  return Offer(rank != 0, rank * 21)

pub fn credits(i:word):word
  value := offer(u8(i))?
  guard value.enabled
  return word(value.credits)
""")
    rows = subprocess.check_output([bins / "nativeC", "tables", source], text=True)
    assert rows.splitlines() == ["offer.enabled\t8\t0\t1\t1", "offer.credits\t8\t0\t21\t42"]
    run = native(bins, source, "credits", build)
    for i, expected in [(0, None), (2, 42), (3, 63), (13, None), (256, None)]:
        result = run(i)
        assert result == observe(bins, source, "credits", i) and result["result"] == expected
    invalid(bins, source, source.read_text().replace("Grade::*.len", "257"), 5, "cannot represent all 257")
    # A lookup writing only the fresh result would lose this edit.
    source.write_text("pub fn bump(edit n:u8):u8\n  tabulate 3\n  n += 1\n  return n\n")
    p = subprocess.run([bins / "nativeC", "tables", source], text=True, capture_output=True)
    assert p.returncode and not p.stdout and "changes its retained index" in p.stderr


def check(bins):
    with tempfile.TemporaryDirectory(prefix="vive-literal-tables-") as temp:
        d = Path(temp).resolve()
        src, lib = d / "client.vive", d / "data.vive"
        computed_record(bins, src, d)
        lib.write_text("table hidden u8\n  7\n")
        assert not subprocess.check_output([bins / "nativeC", "tables", lib], text=True).strip()
        invalid(bins, src, "import data (hidden)\n" + wrapper("hidden"), 1, "does not export")
        invalid(bins, lib, "policy table data u8 offsets ends u8\n", 1, "expected an import")
        lib.write_text('pub table bytes u8 offsets ends u16\n  0 "é # "\n  ""\n  b"\\xFF\\0"\n')
        rows = subprocess.check_output([bins / "nativeC", "tables", lib], text=True).splitlines()
        assert rows[0].split() == ["bytes", "8", "0", "195", "169", "32", "35", "32", "255", "0"]
        assert rows[1].split() == ["ends", "16", "0", "6", "6", "8"]
        for width, spelling, packed in [
            (8, r'be"\0"', 0),
            (16, 'be"é"', 0xC3A9),
            (32, 'be"(c) "', 0x28632920),
            (64, r'be"ID\x00#tag "', 0x4944002374616720),
        ]:
            high = (1 << width) - 1
            lib.write_text(f"pub table values u{width}\n  7 0x0  # a valid zero\n  0X{high:X} {spelling}\n")
            row = subprocess.check_output([bins / "nativeC", "tables", lib], text=True).split()
            assert row == ["values", str(width), "7", "0", str(high), str(packed)]
            lookup, recover = f"lookup{width}", f"recover{width}"
            src.write_text("import data (values)\n" + wrapper("values", lookup) +
                           wrapper("values", recover, True))
            for name in (lookup, recover):
                run = native(bins, src, name, d)
                for x in (0, 1, 2, 3, 4, MAX):
                    found = x < 4 or name == recover
                    word = (7, 0, high, packed)[x] if x < 4 else x if found else None
                    expected = {"status": "ok" if found else "err", "result": word}
                    assert observe(bins, src, name, x) == expected == run(x), (width, x, name)

        # Only the cached prefix must fit u8. The ordinary fallback at index 2
        # still returns the full u64 from the public literal declaration.
        lib.write_text(f"pub table values word\n  7 0 {MAX}\n")
        src.write_text("import data (values)\n" + """
proc mixed in x:word ok = err =
  tabulate u8 2
  call values x else outside
  return ok
outside:
  return err
end
""" + wrapper("mixed", "composed"))
        run = native(bins, src, "composed", d)
        for x, word in enumerate((7, 0, MAX, None)):
            expected = {"status": "ok" if word is not None else "err", "result": word}
            assert observe(bins, src, "composed", x) == expected == run(x)

        invalid(bins, src, "table bad u24\n  1\n", 1, "unsupported table width")
        invalid(bins, src, "table bad u8\n", 1, "at least one entry")
        invalid(bins, src, "table old u8\n  1\nend\n", 3, "dedent")
        invalid(bins, src, "table prices\ncolumns unit:u16\n  1\n", 1, "indented table columns")
        for token, reason in [("256", "does not fit in u8"), ("0xGG", "malformed hexadecimal"),
                              ("word", "expected a word literal"), ("0x10000000000000000", "out of range"),
                              ('be""', "0 bytes, expected 1"), ('be"é"', "2 bytes, expected 1"),
                              (r'be"\xGG"', "expected two hex digits"),
                              (r'"\xff"', 'use b"..."'), (r'"\u{d800}"', "invalid Unicode scalar"),
                              (r'"\u{110000}"', "invalid Unicode scalar")]:
            invalid(bins, src, f"table bad u8\n  1 2\n  3 {token}\n", 3, reason)

        size = 65536
        words = [((i * 257) ^ (i >> 8) ^ 0xA5A5) & 65535 for i in range(size)]
        rows = "\n".join("  " + " ".join(map(str, words[i:i + 64])) for i in range(0, size, 64))
        head = "table data u16\n" + rows
        invalid(bins, src, head + "\n  0\n", 2 + size // 64, "more than 65536 entries")
        src.write_text(head + "\n" + wrapper("data") + """
pub proc digest in count:word out?:word ok = out err =
  locals i:word v:word
  set i 0
  set out 0
loop:
  lt i count -> one done
one:
  set v i
  call data v else bad
  mul out out 33
  xor out out v
  add i i 1
  jump loop
done:
  return ok
bad:
  drop out
  return err
end
""")
        expected = 0
        run = native(bins, src, "lookup", d)
        for i, value in enumerate(words):
            expected = ((expected * 33) ^ value) & MAX
            assert run(i) == {"status": "ok", "result": value}, i
        for i in (size, MAX):
            assert run(i) == {"status": "err", "result": None}
        assert observe(bins, src, "digest", size, "--fuel", "1500000") == {"status": "ok", "result": expected}
        print("literal tables: four widths, source diagnostics, private scope, refusal and all 65,536 rows passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    check(parser.parse_args().bin_dir.resolve())
