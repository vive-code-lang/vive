"""Rebuild callers, grouped workers and imported loops after edits."""
import ctypes
from contextlib import closing
import sqlite3
import subprocess

from check import invoke, run
from edit_plans import build, driver, emit, value


def parallel_results(work):
    """A comparison can invite inlining both dispatch arms and an ordinary call."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="pair"\nversion="1"\n'
                                    '[exports]\npair="vive_pair"\n')
    (work / "lib.vive").write_text("""fn next(x:word):word => x +% 1
pub fn pair(n:word):word !{spawn}
  let a b:word
  invoke parallel next(n, a) | next(7, b)?
  guard a == b
  c := next(a)?
  guard c > a
  return c
""")
    result = invoke(work, work / "cache", "build", "--profile", "release")
    lib = ctypes.CDLL(result["output"])
    assert value(lib, "pair", 7) == (True, 9)
    assert value(lib, "pair", 8) == (False, 99)


def repeated_calls(work):
    """Repeated template sites can share placement while the body changes."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n'
                                    '[exports]\napply="vive_apply"\nother="vive_other"\n')
    for count in (2, 4, 1):
        (work / "lib.vive").write_text(f"""fn bump(n:word) -> x:word => n +% 1
pub fn apply(n:word) -> x:word
  x = n
  static for i in ..{count}
    x = bump(x)?
pub fn other(n:word) -> x:word => n +% 7
""")
        planned, units = emit(work, "warm")
        assert units == emit(work, f"cold-{count}")[1]
        if count == 4:
            assert "vive_apply" in planned and "vive_other" not in planned, planned


def copied_definition(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="copies"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                    '[native]\nlocal=["vive_first","vive_other"]\n')
    program = """places: word
pub fn shift(n):word => n +% 1
pub fn scale(n):word => n *% 2
pub fn process(n) -> result
  total := shift(n)?
  if n == 0 fail
  return total *% 3
pub fn first(n):word => process(n)?
pub fn other(n):word => process(n)?
"""
    modified = program.replace("return total *% 3", "twice := total *% 2\n  return twice +% 1")
    # Reintroduce a previously unreachable helper with a different body.
    cases = [(program, 9), (modified, 7), (program, 9),
             (program.replace("shift(n)?", "scale(n)?"), 12),
             (program.replace("n +% 1", "n +% 4"), 18)]
    for idx, (text, answer) in enumerate(cases):
        (work / "lib.vive").write_text(text)
        result = build(work, f"copy{idx}")
        if idx == 0:
            full = result["plan_workers"]
        if idx in (1, 2):
            assert result["plan_workers"] < full
        lib = ctypes.CDLL(result["output"])
        for name in ("first", "other"):
            assert value(lib, name, 2) == (True, answer)
            assert value(lib, name, 0) == (False, 99)
        assert emit(work, "cache")[1] == emit(work, f"fresh{idx}")[1]

    # Two checked imports of the same size trade places in just one reader.
    source = work / "lib.vive"
    helpers = "pub fn north(n):word => n + 7\npub fn south(n):word => n + 5\n"
    for idx, call in enumerate(("north(south(n)?)?", "south(north(n)?)?")):
        source.write_text("places: word\n" + helpers + "pub fn first(n):word => north(south(n)?)?\n" +
                          f"pub fn other(n):word => {call}\n")
        assert emit(work, "moved")[1] == emit(work, f"plain{idx}")[1]
        with closing(sqlite3.connect(next((work / "moved").rglob("*.sqlite")))) as db:
            terms, = db.execute("SELECT count(value) FROM artifacts WHERE kind='plan-term'").fetchone()
        if idx == 0:
            before = terms
        else:
            assert terms == before


def supplied_branch(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="branch"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\ntotal="vive_total"\n')
    program = """places: word
pub fn select_word(mode n):word
  key := mode
  if key == 1 return n *% 2
  # Keep the fallback above the loop's import budget.
  v := n
  static for i in ..32
    v ^= i
  return v +% 3
pub fn first(n):word => select_word(1, n)?
pub fn other(n):word => select_word(n, n)?
pub fn total(n) -> result
  sum := 0
  for i in ..n
    sum += first(i)?
  return sum
"""
    # Preserve the signature and body size while changing the copied
    # selector, including a second edit that still cannot specialize.
    cases = [("mode", 3), ("n", 3), ("n", 5), ("mode", 5)]
    for i, (slot, addend) in enumerate(cases):
        source = program.replace("key := mode", "key := " + slot).replace("+% 3", f"+% {addend}")
        if i == 3:
            source = source.replace("select_word(1, n)", "select_word(2 >> 1, n)")
        (work / "lib.vive").write_text(source)
        info = build(work, f"branch{i}")
        lib = ctypes.CDLL(info["output"])
        assert value(lib, "first", 7) == (True, 14 if slot == "mode" else 7 + addend)
        assert value(lib, "other", 7) == (True, 7 + addend)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]
        assert value(lib, "total", 2) == (True, 2 if slot == "mode" else 2 + addend)
        # total imports first. Only a fixed mode lets both import select_word.
        imported = info["imported_bodies"]
        copied = imported["vive_total"]
        assert len(copied) == (2 if slot == "mode" else 1)
        assert any(imported[name] for name in copied) == (slot == "mode")
        assert not imported["vive_other"]


def loop_keys(work):
    """Two comparisons per lap can share the same key calculation."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="ordering"\nversion="1"\n'
                                    '[exports]\ncount="vive_count"\n[native]\nmembers="source"\n')
    program = """places: word
arithmetic wrapping
pub fn key(x shift mask keep):word
  rank := {prefix} & 15
  static for bit in ..4
    rank = (rank << shift) | ((x >> bit) & 1)
  return (rank ^ mask) & keep
pub fn less(a b, shift=1, mask=3, keep=255):bool => key(a ..)? < key(b ..)?
pub fn count(n) -> total
  total = 0
  for i in ..n
    if less(0, i)? && less(i, n)? then total += 1
"""
    # A literal prefix fits the shared expression budget. Both keys have the same ordinary price.
    for i, (prefix, expected) in enumerate([("x", 8), ("0", 3), ("x", 8)]):
        (work / "lib.vive").write_text(program.format(prefix=prefix))
        plan = build(work, f"order{i}")
        # count imports less, and the literal prefix lets it also import key.
        assert len(plan["imported_bodies"]["vive_count"]) == (2 if prefix == "0" else 1)
        assert value(ctypes.CDLL(plan["output"]), "count", 9) == (True, expected)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]


def traversal_calls(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="rows"\nversion="1"\nsources=["lib.vive","op.vive"]\n'
                                   '[exports]\nscan="vive_scan"\nwalk="vive_walk"\n[native]\nmembers="source"\n')
    (work / "lib.vive").write_text("""import "op.vive" (transform)
places: word
arithmetic wrapping
pub fn walk(n mode) -> total
  total = 0
  for i in ..n
    total += transform(i)
    if mode != 0 then total ^= i
pub fn scan(n):word
  if n < 100 return walk(n 0)?
  sum := 0
  for i in ..n
    sum += i * i
  return sum
""")
    for stage, costly in enumerate((False, True, False)):
        op = "x ^ (x >> 2) ^ 7" if costly else "x ^ 7"
        (work / "op.vive").write_text(f"places: word\narithmetic wrapping\npub fn transform(x):word => {op}\n")
        plan = build(work, f"steps{stage}")
        # scan can import walk and its nested transform together.
        assert len(plan["imported_bodies"]["vive_scan"]) == (0 if costly else 2)
        expected = sum((x ^ 7) ^ ((x >> 2) if costly else 0) for x in range(9))
        assert value(ctypes.CDLL(plan["output"]), "scan", 9) == (True, expected)


def literal_family(work):
    """A fixed shape exposes a worker and its implementation in the caller's unit."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="shapes"\nversion="1"\n'
                                    'sources=["lib.vive","step.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "step.vive").write_text("""places: word
arithmetic wrapping
pub fn scaled(value width):word
  result := value * width + 7
  for i in ..value
    if i >= width
      result += i * width
      result ^= value + i
  return result
pub fn choose(value width):word
  if width == 4 return scaled(value, width)?
  return value + width
""")
    template = """import "step.vive" (choose, scaled)
places: word
arithmetic wrapping
pub fn first(value):word => choose(value {width})?
pub fn other(value):word => {other}
"""
    for i, (width, other, result, second, copies) in enumerate([
        ("4", "value", 19, 3, 2),
        ("value", "value", 6, 3, 0),
        ("4", "value", 19, 3, 2),
        ("4", "choose(value 5)?", 19, 8, 0),
        ("4", "scaled(value 5)?", 19, 22, 0),
    ]):
        (work / "lib.vive").write_text(template.format(width=width, other=other))
        info = build(work, f"path{i}")
        lib = ctypes.CDLL(info["output"])
        assert value(lib, "first", 3) == (True, result)
        assert value(lib, "other", 3) == (True, second)
        assert len(info["imported_bodies"]["vive_first"]) == copies
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]


def prepared_group(work):
    """Two linked workers share an object. Change the second frame independently."""
    (work / "vive.toml").write_text("""[package]
language = "1"
name = "steps"
version = "1"
[exports]
run = "vive_run"
[native]
local = ["vive_run"]
separate = ["lib.vive#one two"]
together = ["lib.vive#one two"]
""")
    source = """places: word
arithmetic wrapping
fn one(edit sum:word, i a b c d e f g h:word)
  guard i < 12
  sum += i + a + b + c + d + e + f + g + h
  return
fn two(edit sum:word, i a b c d e f g h:word)
  guard i < 9
  sum += 2*(i + a + b + c + d + e + f + g + h)
  return
pub fn run(n a b c d e f g h) -> result
  sum := 0
  for i in 0..n
    one(..)?
    two(.., h: h + i)?
  two(.., i: 0)?
  return sum
"""
    for dynamic in (False, True):
        (work / "lib.vive").write_text(source if dynamic else source.replace("h: h + i", "h: h"))
        files = emit(work, "warm")[1]
        assert files == emit(work, f"fresh{dynamic}")[1]
        lib = ctypes.CDLL(build(work, f"pair{dynamic}")["output"])
        word = ctypes.c_uint64
        result = word()
        run = lib.vive_run
        run.argtypes, run.restype = [word]*9 + [ctypes.POINTER(word)], ctypes.c_bool
        assert run(4, *range(1,9), result)
        assert result.value == 72 + sum(3*(i + 36) + 2*i*dynamic for i in range(4))
        assert not run(10, *range(1,9), result)

    # A prepared worker can have a wide argument frame and no local slot after it.
    (work / "lib.vive").write_text(source.replace("sum += i + a + b + c + d + e + f + g + h", "sum += h"))
    assert emit(work, "warm", "--debug-info")[1] == emit(work, "freshDebug", "--debug-info")[1]

    # An edit can introduce a different floating-point mode into one member.
    (work / "lib.vive").write_text(source.replace("sum += 2*(i", "v := f32(i) + f32(i)\n  sum += 2*(v.bits"))
    bad = subprocess.run([driver, "package", "emit", work, "--cache", work / "warm", "-o", work / "out"],
                         capture_output=True, text=True)
    assert bad.returncode and "floating-point modes" in bad.stderr, bad.stderr


def grouped_workers(work):
    manifest, source = work / "vive.toml", work / "lib.vive"
    config = ('[package]\nlanguage="1"\nname="readers"\nversion="1"\n'
              '[[exports]]\nprocedures="first indexed"\n'
              '[native]\nlocal=["lib.vive#first indexed"]\n')
    body = """places: word
pub fn first(src:bytes i) -> n
  n = fetch(src, 0)?
  return i +% n
pub fn indexed(src:bytes i) -> n => fetch(src, i)?
fn fetch(src:bytes i) -> n => src.u8[i] ^ {mask}
"""
    manifest.write_text(config)
    source.write_text(body.format(mask=0))
    _, before = emit(work, "warm")
    manifest.write_text(config + 'together=["lib.vive#first indexed"]\n')
    for mask in (0, 7):
        source.write_text(body.format(mask=mask))
        planned, files = emit(work, "warm")
        if not mask:
            assert not planned and len(files) == len(before) - 1
        assert files == emit(work, f"cold{mask}")[1]
        assert files["package.h"] == before["package.h"]
        lib = ctypes.CDLL(build(work, f"group{mask}")["output"])
        word = ctypes.c_uint64
        for fn in (lib.vive_first, lib.vive_indexed):
            fn.restype = ctypes.c_bool
            fn.argtypes = (ctypes.c_char_p, ctypes.c_size_t, word, ctypes.POINTER(word))
        result = word()
        assert lib.vive_first(b"AB", 2, 1, result) and result.value == (65 ^ mask) + 1
        assert lib.vive_indexed(b"AB", 2, 1, result) and result.value == 66 ^ mask
        assert not lib.vive_indexed(b"AB", 2, 2, result)
    # Editing one entry moves the shared helper without replanning its other caller.
    source.write_text(body.format(mask=7).replace("return i +% n", "extra := i +% 1\n  return extra +% n"))
    assert emit(work, "warm")[1] == emit(work, "shifted")[1]
    manifest.write_text(config)
    assert emit(work, "warm")[1] == emit(work, "ungrouped")[1]


if __name__ == "__main__":
    run(parallel_results)
    run(repeated_calls)
    run(grouped_workers, prepared_group)
    run(copied_definition)
    run(supplied_branch)
    run(loop_keys)
    run(traversal_calls)
    run(literal_family)
