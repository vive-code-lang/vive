"""Check scalar, branch and return outcomes after a package edit."""
import ctypes
import json
import subprocess

from check import run
from edit_plans import build, driver, emit, value


def scalar_expressions(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="words"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                    '[native]\nseparate=["lib.vive#scale"]\n')
    source = work / "lib.vive"
    body = """places: word
pub proc wrap in x:word out?:word ok = out err =
  locals y:word delta:word
  set y x
  {extra}
  shr y y 1
  set delta {step}
  add out y delta
  return ok
end
pub fn scale(x) -> y => x *% {factor}
pub fn first(x) -> y => wrap(x)? ^ scale(x)?
pub fn other(x) -> y => wrap(x)? +% scale(x)?
"""
    # A named constant costs no arithmetic. One extra copy fits in the
    # result store budget, while two copies need their shared worker.
    two = "set y x\n  set y x"
    for i, (extra, step, factor) in enumerate(((two, 2, 3), ("set y x", 2, 3),
                                                ("", 4, 3), ("", 4, 5), (two, 4, 5))):
        source.write_text(body.format(extra=extra, step=step, factor=factor))
        plan = build(work, f"scalar{i}")
        lib = ctypes.CDLL(plan["output"])
        assert value(lib, "first", 7) == (True, (3 + step) ^ (7 * factor))
        assert value(lib, "other", 7) == (True, (3 + step) + (7 * factor))
        assert len(plan["imported_bodies"]["vive_first"]) == (0 if extra == two else 1)
        if i == 3:
            assert len(plan["objects"]) == 1


def refusal_results(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="digits"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "lib.vive").write_text("""places: word
arithmetic wrapping
pub fn decimal(n) -> value ! error
  out := 0
  let digit:word
  static for shift in [8 4 0]
    digit = (n >> shift) & 15
    error = shift
    guard digit < 10
    out = 10 * out + digit
  drop error
  return out
pub fn other(n):word => decimal(n)?
pub fn first(n):word
  sum := 0
  for i in ..n
    if try invoke decimal(i, x, error) then sum += x
    else sum += error
  return sum
""")
    plan = build(work, "digits")
    assert plan["imported_bodies"]["vive_first"]
    lib = ctypes.CDLL(plan["output"])
    assert value(lib, "other", 0x123) == (True, 123)
    # 0x00 through 0x99 contribute 0 through 99. Only 0xa0 has a
    # bad tens digit, at shift 4. Bad units digits contribute zero.
    assert value(lib, "first", 0xa1) == (True, 4950 + 4)


def length_expressions(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="shapes"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nzero="vive_zero"\n')
    body = """places: word
pub fn zero(data:view<word>):word => {value} == 0
pub fn first(n):word
  row:word[4] := ..0
  guard zero(row[..n])? != 0
  return n
"""
    for i, access in enumerate(("data.len", "data[0]", "data.len")):
        (work / "lib.vive").write_text(body.format(value=access))
        plan = build(work, f"view{i}")
        lib = ctypes.CDLL(plan["output"])
        length = access == "data.len"
        assert value(lib, "first", 0) == ((True, 0) if length else (False, 99))
        assert value(lib, "first", 1) == ((False, 99) if length else (True, 1))
        assert bool(plan["imported_bodies"]["vive_first"]) == length


def narrow_results(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="widths"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    body = """places: word
pub fn advance(n:u16) -> next:u16 => n + {step}
pub fn compact(n) -> value:u8
  u8.from_word value n ?
pub fn first(n) -> out
  next := advance(u16(n))?
  return word(compact(word(next))?)
pub fn other(n) -> out
  next := advance(u16(n))?
  return word(compact(word(next))?) + 1
"""
    for i, step in enumerate((1, 2, 1)):
        (work / "lib.vive").write_text(body.format(step=step))
        plan = build(work, i)
        lib = ctypes.CDLL(plan["output"])
        for name, extra in (("first", 0), ("other", 1)):
            assert len(plan["imported_bodies"]["vive_" + name]) == 2
            for n in (0, 253, 254, 255, 65534, 65535):
                expected = (True, n + step + extra) if n + step <= 255 else (False, 99)
                assert value(lib, name, n) == expected


def tuple_results(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="tuple"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    body = """places: word
pub fn valid(n)
  guard n <= {limit}
pub fn split(n) -> lo hi
  {guard}
  if n < 128 return n, 0
  return n & 127, n >> 7
pub fn first(n) -> x
  valid(n)?
  x x = split(n)?
pub fn other(n) -> x
  valid(n)?
  lo hi := split(n)?
  return lo ^ hi
"""
    # Distinct destinations can receive the results in place. A repeated
    # destination must publish in order, even after an import changes.
    for i, (guard, limit) in enumerate((("", 300), ("guard n != 0", 300),
                                        ("guard n != 0", 400), ("", 300))):
        (work / "lib.vive").write_text(body.format(guard=guard, limit=limit))
        plan = build(work, i)
        lib = ctypes.CDLL(plan["output"])
        assert len(plan["imported_bodies"]["vive_first"]) == 2
        assert value(lib, "first", 384) == ((False, 99) if limit == 300 else (True, 3))
        assert value(lib, "first", 257) == (True, 2)
        assert value(lib, "other", 257) == (True, 3)
        assert value(lib, "first", 0) == ((False, 99) if guard else (True, 0))


def scalar_paths(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="paths"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    source = """places: word
pub fn choose(edit n) -> result
  if n < 5
    result = n +% 1
  else
    {arm}
pub fn first(val n) -> out
  chosen := choose(edit n)?
  return n +% chosen
pub fn other(val n) -> out => choose(edit n)?
"""
    (work / "out").mkdir()
    user_file = "unit_" + "0" * 64 + ".c"
    (work / "out" / user_file).write_bytes(b"int host;")
    for i, (arm, expected, inline) in enumerate([
        ("result = 4", (True, 11), True),
        ("fail", (False, 99), True),
        ("n = 2\n    result = 4", (True, 6), False),
        ("divmod result rem 80 n ?", (True, 18), True),
        ("divmod result n 80 n ?", (True, 14), False),
        ("divmod result rem 80 0 ?", (False, 99), True),
        ("result = 8", (True, 15), True),
    ]):
        (work / "lib.vive").write_text(source.format(arm=arm))
        plan = build(work, f"path{i}")
        lib = ctypes.CDLL(plan["output"])
        assert value(lib, "first", 2) == (True, 5)
        assert value(lib, "first", 7) == expected
        assert bool(plan["imported_bodies"]["vive_first"]) == inline
        files = emit(work, "warm")[1]
        assert files == emit(work, f"cold{i}")[1]
        assert files[user_file] == b"int host;"
        if i == 0:
            local = set(files)
        # The shared worker preserves writes to the live argument.
        assert len(files.keys() - local) == int(not inline)


def scalar_conditions(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="flags"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    source = """places: word
fn marked(n) -> bit => (n & 31) > {bound}
pub fn first(n) -> out
  let bit
  invoke marked n bit -> check, check
  check:
  if bit != 0 return n
  return 42
pub fn other(n) -> out
  value := marked(n)?
  select.eq out value 0 n 7
"""
    # Test the joined result of a total call and an ordinary success
    # value. Changing the predicate must update both callers.
    for bound in (4, 6):
        (work / "lib.vive").write_text(source.format(bound=bound))
        lib = ctypes.CDLL(build(work, f"flag{bound}")["output"])
        assert value(lib, "first", 37) == (True, 37 if bound == 4 else 42)
        assert value(lib, "other", 37) == (True, 7 if bound == 4 else 37)
        files = emit(work, "warm")[1]
        assert files == emit(work, f"cold{bound}")[1]
        assert all(b"if (vv_p_" not in code for code in files.values())


def scalar_stores(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="words"\nversion="1"\n'
                                    '[exports]\nstamp="vive_stamp"\n')
    source = """places: word
fn marked(x) -> value
  let low
  {bits} = x & 15
  select.eq value {bits} 0 {choice} x
pub fn stamp(edit dst:mutbytes, src:bytes)
  for i, x in src.u16be
    x = marked(x)?
    dst.u16le[@i * 2] = x
"""
    # A same-size edit changes whether the result fits. Earlier stores
    # must survive a refusal, and the original high bits remain live.
    for i, (bits, choice, fits) in enumerate([
        ("low", 7, True), ("low", 65536, False), ("value", 9, True),
    ]):
        (work / "lib.vive").write_text(source.format(bits=bits,choice=choice))
        plan = build(work, f"word{i}")
        stamp = ctypes.CDLL(plan["output"]).vive_stamp
        stamp.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t)
        stamp.restype = ctypes.c_bool
        output = ctypes.create_string_buffer(4)
        assert stamp(output, 4, b"\x91\x23\x90\x00", 4) == fits
        assert output.raw == b"\x23\x91" + (choice if fits else 0).to_bytes(2, "little")
        files = emit(work, "warm")[1]
        assert files == emit(work, f"cold{i}")[1]
        assert any(b"value > UINT64_C(65535)" in body for body in files.values()) == (not fits)


def table_comparisons(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="table"\nversion="1"\n[exports]\n'
                                    'probe="vive_probe"\n')
    source = work / "lib.vive"
    body = """pub fn probe(name:bytes start skip count) -> out
  pos := skip
  index := start
  stop := start + count
  a b:word := ..0
  while index < stop
    a = name[pos]
    b = bytes_at[index]
    guard a == b
    pos += 1
    index += 1
  return index + pos + a + b
"""
    source.write_text('import "values.vive" (bytes_at)\narithmetic wrapping\nplaces: word\n' + body)
    word = ctypes.c_uint64
    for i, (width, byte) in enumerate([("u8", 4), ("u16", 260), ("u8", 5)]):
        (work / "values.vive").write_text(f"pub table bytes_at {width}\n  1 2 3 {byte}\nend\n")
        build(work, str(i))
        probe = ctypes.CDLL(str(work / f"{i}.so")).vive_probe
        probe.argtypes = (ctypes.c_char_p, ctypes.c_size_t, word, word, word, ctypes.POINTER(word))
        probe.restype = ctypes.c_bool
        for data, start, skip, count, result in [
            (b"", 4, 1, 0, 5), (b"\xff\2\3", 1, 1, 2, 12),
            (bytes([3, byte & 255]), 2, 0, 2, 6 + 2 * byte if byte < 256 else None),
            (b"\1", 0, 0, 2, None), (b"\2\4", 1, 0, 2, None),
            (b"\1", 4, 0, 1, None),
        ]:
            tag = word(20)
            assert probe(data, len(data), start, skip, count, ctypes.byref(tag)) == (result is not None)
            assert tag.value == (20 if result is None else result)

    # Each selected inline export contributes a table to the same header.
    with source.open("a") as out:
        out.write("table other_at u8\n  8 9\nend\n")
        out.write(body.replace("probe", "second").replace("bytes_at", "other_at"))
    with (work / "vive.toml").open("a") as out:
        out.write('second="vive_second"\n[native]\ninline=["vive_probe","vive_second"]\n')
    subprocess.check_output([driver, "build", work, "--header", work/"api.h", "-o", work/"inline.so"])
    (work / "client.c").write_text("""#include "api.h"
int main(void) {
    const uint8_t data[] = {1, 2, 8, 9};
    uint64_t result;
    return !vive_probe(data, 4, 0, 0, 2, &result) || result != 8
        || !vive_second(data, 4, 0, 2, 2, &result) || result != 24;
}
""")
    subprocess.run(["cc", "-I", driver.parent/"core/runtime", work/"client.c", work/"inline.so",
                    "-o", work/"client"], check=True)
    subprocess.run([work/"client"], check=True)


def nested_outcomes(work):
    provider = work / "arithmetic"
    provider.mkdir()
    (provider / "vive.toml").write_text('[package]\nlanguage="1"\nname="arithmetic"\nversion="1"\n')
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="outcomes"\nversion="1"\n'
                                    '[dependencies]\narithmetic = {path="arithmetic"}\n'
                                    '[exports]\npair="vive_pair"\n')
    (work / "lib.vive").write_text("""import "step.vive" (step)
places: word
pub record Span repr C start stop derive copy forget
pub fn advance(input) -> next => step(input)?
pub fn pair(input) -> left right:Span
  left = .(0 input)
  right = .(input, advance(input)?)
""")
    (work / "step.vive").write_text("import arithmetic (bump)\npub fn step(n:word) -> next:word => bump(n)?\n")
    leaf = provider / "lib.vive"
    original = "pub fn bump(n:word) -> next:word => n +% 1\n"
    leaf.write_text(original)
    _, before = emit(work, "warm")
    # A refusal now reaches the pair through its local wrappers. The first result
    # already owns its storage, so the old successful plan cannot be reused.
    leaf.write_text("pub fn bump(n:word) -> next:word\n  guard n != 0\n  return n +% 1\n")
    trial = subprocess.run([driver, "package", "emit", work, "--cache", work / "warm", "-o", work / "out"],
                           capture_output=True)
    assert trial.returncode and b"'left' must be vacant" in trial.stderr, trial.stderr
    leaf.write_text(original)
    assert emit(work, "warm")[1] == before


def guarded_scalar(work):
    """Fixed and dynamic callers can share a checked word algorithm."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="pitch"\nversion="1"\n'
                                    '[exports]\nspread="vive_spread"\nlookup="vive_lookup"\n'
                                    '[dependencies]\nstd={modules="bit_unpack"}\n')
    (work / "lib.vive").write_text("""import std.bit_unpack (bits_spread_lanes)
places: word
arithmetic wrapping
pub fn spread(src:bytes, edit dst:mutbytes, count)
  guard count <= src.len / 8 && count <= dst.len / 8
  for i in ..count
    x := src.u64le[@8 * i]
    dst.u64le[@8 * i] = bits_spread_lanes(x 5)?
pub fn lookup(x width):word => bits_spread_lanes(x width)?
""")
    info = build(work, "bits")
    report = json.loads(subprocess.check_output(
        [driver, "package", "loops", work, "--cache", work / "cache", "--entry", "spread"]))
    assert any(o["kind"] == "lanes" and o["disposition"] == "selected"
               for u in report["units"].values() for p in u["profiles"] if p["source"] == "spread"
               for o in p["plan"]["offers"])
    lib = ctypes.CDLL(info["output"])
    word, size, ptr = ctypes.c_uint64, ctypes.c_size_t, ctypes.c_void_p
    lib.vive_spread.argtypes, lib.vive_spread.restype = (ptr, size, ptr, size, word), ctypes.c_bool
    lib.vive_lookup.argtypes, lib.vive_lookup.restype = (word, word, ptr), ctypes.c_bool
    values = [0xFEDCBA9876543210 >> i for i in range(23)]
    src = b"".join(x.to_bytes(8, "little") for x in values)
    dst = ctypes.create_string_buffer(len(src))
    assert lib.vive_spread(src, len(src), dst, len(dst), len(values))
    assert dst.raw == bytes(x >> (5*i) & 31 for x in values for i in range(8))
    out = word(99)
    assert not lib.vive_lookup(17, 9, ctypes.byref(out)) and out.value == 99


def literal_division(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="masks"\nversion="1"\n[exports]\nboth="vive_both"\n')
    program = """places: word
pub fn repeating(key fallback) -> result
  width := if key == 1 then 1 else FIELD
  period := (1 << (width *% 2)) -% 1
  mask := (word.max / period) *% ((1 << width) -% 1)
  return mask & INPUT
pub fn both(n) -> result => (n & repeating(1, n)?) ^ repeating(2, n)?
"""
    # The second actual can select a zero divisor, an out-of-range shift,
    # or a dynamic field. Keep their ordinary placement and error output.
    cases = [("2", "word.max"), ("0", "word.max"), ("32", "word.max"), ("fallback", "word.max"),
             ("2", "fallback"), ("2", "word.max")]
    for i, (field, operand) in enumerate(cases):
        (work / "lib.vive").write_text(program.replace("FIELD", field).replace("INPUT", operand))
        info = build(work, f"mask{i}")
        assert bool(info["imported_bodies"]["vive_both"]) == (field == "2")
        width = 7 if field == "fallback" else int(field)
        ok = 0 < width < 32
        mask = (2**64 - 1) // ((1 << (2 * width)) - 1) * ((1 << width) - 1) if ok else 0
        if operand == "fallback":
            mask &= 7
        assert value(ctypes.CDLL(info["output"]), "both", 7) == (ok, 5 ^ mask if ok else 99)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]


if __name__ == "__main__":
    run(scalar_expressions)
    run(refusal_results)
    run(length_expressions)
    run(tuple_results)
    run(narrow_results)
    run(scalar_paths)
    run(scalar_conditions)
    run(scalar_stores)
    run(table_comparisons)
    run(guarded_scalar)
    run(literal_division)
    run(nested_outcomes)
