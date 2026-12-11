"""Observe native edits with shared callees and a dormant loop import."""
import ctypes
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import tempfile

driver = Path(__file__).resolve().parents[4] / "vive"


def build(work, stage):
    result = subprocess.check_output([driver, "build", work, "--cache", work/"cache", "-o", work/f"{stage}.so"])
    return json.loads(result)


def value(lib, name, n):
    word = ctypes.c_uint64
    call = getattr(lib, "vive_" + name)
    call.argtypes, call.restype = (word, ctypes.POINTER(word)), ctypes.c_bool
    out = word(99)
    return call(n, out), out.value


def emit(work, cache, *flags):
    out = work / "out"
    info = json.loads(subprocess.check_output(
        [driver, "package", "emit", work, "--cache", work / cache, "-o", out, *flags]))
    return info["planned"], {p.name: p.read_bytes() for p in out.iterdir() if p.is_file()}


def toolchain_edits(work):
    """Nested compiler options and linker inputs affect different build stages."""
    (work / "vive.toml").write_text('[package]\nname="flags"\nversion="1"\n'
                                    '[exports]\nlevel="vive_level"\n[native]\n'
                                    'trust=["flags@1/lib.vive"]\nheaders={"flags@1/lib.vive"="level.h"}\n')
    (work / "lib.vive").write_text("extern c number() -> n:word = const LEVEL value\n"
                                   "fn level(x:word) -> n:word = x +% number()?\n")
    (work / "level.h").write_text("#include <offset.h>\nunsigned extra(void);\n#define LEVEL (BASE + OFFSET + extra())\n")
    for offset in (0, 4):
        directory = work / str(offset)
        directory.mkdir()
        (directory / "offset.h").write_text(f"#define OFFSET {offset}\n")
    extra = work / "extra.c"
    extra.write_text("unsigned extra(void) { return EXTRA; }\n")
    compiler, nested, linker = (work / name for name in ("cc", "nested flags", "ld"))
    compiler.write_text(f'@"{nested}"')
    nested.write_text("-DBASE=1")
    linker.write_text(f'"{extra}" -DEXTRA=10')

    def compile_package(offset=0):
        return json.loads(subprocess.check_output([
            driver, "build", work, "--cache", work / "cache", f"--cflag=@{compiler}", f"--ldflag=@{linker}"
        ], env={**os.environ, "CPATH": str(work / str(offset))}))

    compile_package()
    assert compile_package()["cache_hit"]
    nested.write_text("-DBASE=2")
    assert compile_package()["objects"]
    linker.write_text(f'"{extra}" -DEXTRA=20')
    linked = compile_package()
    assert linked["linked"] and not linked["objects"]
    redirected = compile_package(offset=4)
    assert value(ctypes.CDLL(redirected["output"]), "level", 3) == (True, 29)


def repeated_calls(work):
    """Repeated template sites can share placement while the body changes."""
    (work / "vive.toml").write_text('[package]\nname="edits"\nversion="1"\n'
                                    '[exports]\napply="vive_apply"\nother="vive_other"\n')
    for count in (2, 4, 1):
        (work / "lib.vive").write_text(f"""private bump(n:word) -> x:word = n +% 1
fn apply(n:word) -> x:word
  x = n
  static for i in ..{count}
    x = bump(x)?
fn other(n:word) -> x:word = n +% 7
""")
        planned, units = emit(work, "warm")
        assert units == emit(work, f"cold-{count}")[1]
        if count == 4:
            assert "vive_apply" in planned and "vive_other" not in planned, planned


def service_edits(work):
    """Render a shared table under one policy from a recent plan and from disk."""
    import sys
    from contextlib import nullcontext, redirect_stdout
    from io import StringIO
    from unittest.mock import patch
    with patch.object(sys, "path", [str(driver.parent / "core/tools/packages"), *sys.path]):
        import build as package_driver

    (work / "vive.toml").write_text('[package]\nname="edits"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\npigment="vive_pigment"\n'
                                     '[native]\nseparate=["step.vive#shade"]\n')
    caller = '''import step.vive
fn first(n:word) -> x:word = step(n)?
fn other(n:word) -> x:word = n +% 4
private fn tint edit key:word
  tabulate u8 16
  i := key
  if i >= {limit} fail
  key = shade(i)?
fn pigment i:word -> :word
  v = i
  tint(edit v)?
  v
'''
    binary = driver.parent / "core/.lake/build/bin/packageCore"
    with package_driver.package_compiler(binary) as call:
        def run(mode, source, output):
            # One request between planning and emission invalidates the shortcut.
            if delta == 3 and mode == "emit-many":
                call("declarations", package_driver.write(work/"empty", []), work/"names")
            return call(mode, source, output)

        with patch.object(package_driver, "package_compiler", lambda _: nullcontext(run)):
            for delta, limit in ((1, 16), (2, 16), (3, 32)):
                (work / "lib.vive").write_text(caller.format(limit=limit))
                step = f"fn step(n:word) -> x:word\n  tabulate 16\n  return n +% {delta}\n"
                (work / "step.vive").write_text(step + f"fn shade(i:word) -> x:word = i +% {delta}\n")
                output = work / f"step{delta}.so"
                with redirect_stdout(StringIO()) as result:
                    assert not package_driver.main(["build", str(work), "--cache", str(work/"cache"), "-o", str(output)])
                objects = json.loads(result.getvalue())["objects"]
                # Only the fallback outside the table needs a native shade worker.
                assert any("shade" in name for name in objects) == (limit > 16)
                if delta != 1:
                    assert "vive_other" not in objects
                lib = ctypes.CDLL(str(output))
                for key in (10, 20):
                    assert value(lib, "first", key) == (True, key + delta)
                assert value(lib, "other", 10) == (True, 14)
                for i in (15, 16, 31, 32, 2**64 - 1):
                    expected = (True, i + delta) if i < limit else (False, 99)
                    assert value(lib, "pigment", i) == expected

    # Model two hosts with identical compiler paths, stamps and flags.
    args = ["build", str(work), "--cache", str(work/"cache"), "-o", str(work/"native.so")]
    with patch.object(package_driver.toolchain, "boot_session", side_effect=["one", "one", "two"]):
        for rebuild in (True, False, True):
            with redirect_stdout(StringIO()) as result:
                assert not package_driver.main([*args, "--cflag=-mtune=native"])
            report = json.loads(result.getvalue())
            assert bool(report["objects"]) == report["linked"] == rebuild
            assert not report["checked"] and not report["plan_rebuilt"]

    # The outer table's 16 valid rows exercise only part of its helper.
    (work / "lib.vive").write_text(caller.format(limit=16))
    (work / "step.vive").write_text(step + "fn shade(i:word) -> x:word\n  tabulate 17\n  guard i < 16\n  return i\n")
    failed = subprocess.run([driver, "build", work, "--cache", work/"cache", "-o", work/"bad.so"],
                            capture_output=True, text=True)
    assert failed.returncode and "'shade'[16]: initializer refused" in failed.stderr, failed.stderr


def image_ownership(work):
    """Editing a shared table recompiles its provider, even with a local copy."""
    (work / "vive.toml").write_text('[package]\nname="colors"\nversion="1"\n[exports]\n'
                                    'consume="vive_consume"\nreader="vive_reader"\n'
                                    '[native]\nlocal=["lib.vive#consume"]\n')
    (work / "lib.vive").write_text("""import rows.vive
fn consume i:word -> :word
  v = reader(i)?
  v +% 4
""")
    for shift in (1, 2):
        (work / "rows.vive").write_text(f"""private fn shade i:word -> :u8
  tabulate 16
  guard i < 16
  u8(i +% {shift})
fn reader i:word -> :word = word(shade(i)?)
""")
        report = build(work, shift)
        if shift == 2:
            reader, = (name for names in report["imported_bodies"].values() for name in names)
            assert report["objects"] == [reader], report
        lib = ctypes.CDLL(str(work / f"{shift}.so"))
        assert value(lib, "consume", 7) == (True, 11 + shift)


def field_locations(work):
    (work / "vive.toml").write_text('[package]\nname="edits"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                     '[native]\nlocal=["lib.vive#other"]\n'
                                     '[native.reborrow]\nvive_other=["p"]\n')
    source = work / "lib.vive"
    body = """places: word
private fn helper(n) -> y
  return n
record Part repr C index:word derive copy forget
fn first(n) -> y = helper(n)?
fn other(p:ref<Part>) -> x = p.index +% 1
"""
    source.write_text(body)
    emit(work, "warm")
    emit(work, "warm", "--debug-info")
    source.write_text(body.replace("helper(n) -> y\n  return n", "helper(n base) -> y\n  v = n +% base\n  return v")
                      .replace("helper(n)?", "helper(n, 5)?"))
    planned, files = emit(work, "warm")
    assert planned == ["vive_first"] and files == emit(work, "cold")[1]
    assert emit(work, "warm", "--debug-info")[1] == emit(work, "cold", "--debug-info")[1]

    # The helper now needs the bound worker's ordinary source entry.
    source.write_text(source.read_text().replace("  return v", "  return relay(v)?") +
                      "private fn relay(n) -> y\n  row := Part(n)\n  return other(&row)?\n")
    lib = work / "linked.so"
    subprocess.check_output([driver, "build", work, "--cache", work / "warm", "-o", lib])
    assert value(ctypes.CDLL(str(lib)), "first", 7) == (True, 13)

    # Restore a retired name after its caller, with a different body.
    source.write_text(body.replace("helper", "prior"))
    emit(work, "warm")
    source.write_text(body.replace("private fn helper(n) -> y\n  return n\n", "") +
                      "private fn helper(n) -> y = n +% 2\n")
    assert emit(work, "warm", "--debug-info")[1] == emit(work, "fresh", "--debug-info")[1]


def layout_only(work):
    (work / "vive.toml").write_text('[package]\nname="inline"\nversion="1"\n'
                                    '[exports]\ncharge="vive_charge"\n')
    (work / "lib.vive").write_text("""import entries.vive
private fn stride<T>() -> size:word = sizeof<Entry<T>>()
fn charge(n:word) -> total:word = n * stride<slots<u16>>()?
""")
    # Neither the signatures nor the symbolic width of Entry<T> changes.
    # Only the concrete layout gains padding before and after the descriptor.
    for i, (fields, width) in enumerate([("payload:T left right:u8", 40),
                                         ("left:u8 payload:T right:u8", 48)]):
        (work / "entries.vive").write_text(f"record Entry<T> {fields}\n")
        build(work, i)
        assert value(ctypes.CDLL(str(work / f"{i}.so")), "charge", 5) == (True, 5 * width)


def projected_fields(work):
    (work / "vive.toml").write_text('[package]\nname="charges"\nversion="1"\n'
                                    '[[exports]]\nprefix="vive_"\nprocedures=["charge","pick","scan"]\n')
    word = ctypes.c_uint64
    class Store(ctypes.Structure):
        _fields_ = [("first", word * 2), ("others", (word * 2) * 2)]

    source = Store()
    source.first[0], source.others[1][0] = 11, 23
    indices = (word * 3)(0, 1, 2)
    for field in ("first", "others[i]"):
        (work / "lib.vive").write_text(f"""places: word
struct Item values:word[2]
struct Store first:Item others:Item[2]
fn charge item:&Item i =>
  if i == 0 return 7
  item.values[i - 1] +% i
fn pick source:&Store i => charge(&source.{field}, i)?
fn scan source:&Store indices:word[] -> total ! total
  total = 0
  for i in indices
    total +%= pick(source, i)?
""")
        fixed = field == "first"
        plan = build(work, "projected" if fixed else "indexed")
        imports = plan["imported_bodies"]["vive_scan"]
        assert any(name.endswith("_charge") for name in imports) == fixed
        scan = ctypes.CDLL(plan["output"]).vive_scan
        scan.argtypes = (ctypes.POINTER(Store), ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word))
        scan.restype = ctypes.c_bool
        total = word()
        assert scan(source, indices, 2, total)
        assert total.value == (19 if fixed else 31)
        total.value = 99
        assert scan(source, indices, 3, total) == fixed
        # The C export writes its scalar output only on success.
        assert total.value == (21 if fixed else 99)


def transparent_transfers(work):
    (work / "vive.toml").write_text('[package]\nname="fields"\nversion="1"\nsources=["box.vive","lib.vive"]\n'
                                    '[dependencies]\nstd={modules=["swap"]}\n'
                                    '[exports]\nfirst="vive_first"\nsecond="vive_second"\nidle="vive_idle"\n')
    (work / "lib.vive").write_text("""import box.vive
fn first(x:word) -> y:word
  b := wrap(x)?
  return read_box(&b)?
fn second(x:word) -> y:word
  b := wrap(x)?
  next := wrap(x +% 1)?
  swap(edit b next)?
  return read_box(&b)?
fn idle(x:word) -> y:word = x +% 2
""")
    # Preserve the signature and effects as the field computation crosses
    # the import budget, then crosses it in the other direction.
    for i, (expr, bias, copied) in enumerate([
        ("box.item", 0, True),
        ("(box.item & 31) +% (box.item >> 5) +% 2", 2, True),
        ("(box.item & 31) +% ((box.item >> 5) & 31) +% 2", 2, False),
        ("box.item +% 3", 3, True),
    ]):
        (work / "box.vive").write_text("private record Box item:word derive copy forget\n"
                                       "fn wrap ?box:Box x:word -> box = Box(x)\n"
                                       f"fn read_box(box:ref<Box>) -> item:word = {expr}\n")
        plan = build(work, f"transfer{i}")
        lib = ctypes.CDLL(plan["output"])
        for name, result in (("first", 10), ("second", 11)):
            assert value(lib, name, 10) == (True, result + bias)
            assert len(plan["imported_bodies"]["vive_" + name]) == 1 + copied + (name == "second")
        if i:
            assert "vive_idle" not in plan["planned"]


def literal_transfers(work):
    (work / "vive.toml").write_text('[package]\nname="pairs"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nsecond="vive_second"\n')
    source = work / "lib.vive"
    header = "private record Pair lo hi:word derive copy forget\nfn pair() -> :Pair\n"
    body = """  return .(13 29)
fn first(x:word) -> n:word
  p := pair()?
  return x +% p.lo
fn second(x:word) -> n:word
  p := pair()?
  return x +% p.hi
"""
    for i, size in enumerate((None, 1, 2**64 - 1, None)):
        reserve = "" if size is None else f"  let rows:buffer<word>\n  buffer.init rows {size} ?\n  drop rows\n"
        source.write_text(header + reserve + body)
        plan = build(work, f"literal{i}")
        lib = ctypes.CDLL(plan["output"])
        for name, result in (("first", 23), ("second", 39)):
            expect = (False, 99) if size == 2**64 - 1 else (True, result)
            assert value(lib, name, 10) == expect
            assert bool(plan["imported_bodies"]["vive_" + name]) == (size is None)


def scalar_expressions(work):
    (work / "vive.toml").write_text('[package]\nname="words"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                    '[native]\nseparate=["lib.vive#scale"]\n')
    source = work / "lib.vive"
    body = """places: word
proc wrap in x:word out?:word ok = out err =
  locals y:word delta:word
  set y x
  {extra}
  shr y y 1
  set delta {step}
  add out y delta
  return ok
end
fn scale x -> y = x *% {factor}
fn first x -> y = wrap(x)? ^ scale(x)?
fn other x -> y = wrap(x)? +% scale(x)?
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
    (work / "vive.toml").write_text('[package]\nname="digits"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "lib.vive").write_text("""defaults word wrapping
fn decimal n -> value ! error
  out = 0
  static for shift in [8 4 0]
    digit = (n >> shift) & 15
    error = shift
    guard digit < 10
    out = 10 * out + digit
  drop error
  out
fn other n => decimal(n)?
fn first n =>
  sum = 0
  for i in ..n
    if try decimal i x error then sum += x
    else sum += error
  sum
""")
    plan = build(work, "digits")
    assert plan["imported_bodies"]["vive_first"]
    lib = ctypes.CDLL(plan["output"])
    assert value(lib, "other", 0x123) == (True, 123)
    # 0x00 through 0x99 contribute 0 through 99. Only 0xa0 has a
    # bad tens digit, at shift 4. Bad units digits contribute zero.
    assert value(lib, "first", 0xa1) == (True, 4950 + 4)


def length_expressions(work):
    (work / "vive.toml").write_text('[package]\nname="shapes"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nzero="vive_zero"\n')
    body = """places: word
fn zero data:view<word> => {value} == 0
fn first n =>
  let row:word[4] = ..0
  guard zero(row[..n])?
  n
"""
    for i, access in enumerate(("data.len", "data[0]", "data.len")):
        (work / "lib.vive").write_text(body.format(value=access))
        plan = build(work, f"view{i}")
        lib = ctypes.CDLL(plan["output"])
        length = access == "data.len"
        assert value(lib, "first", 0) == ((True, 0) if length else (False, 99))
        assert value(lib, "first", 1) == ((False, 99) if length else (True, 1))
        assert bool(plan["imported_bodies"]["vive_first"]) == length


def separate_view(work):
    """An opaque byte reader's body can change without changing its callers."""
    (work / "vive.toml").write_text('[package]\nname="views"\nversion="1"\n'
                                    '[exports]\na="vive_a"\nb="vive_b"\n'
                                    '[native]\nseparate=["read.vive"]\n')
    (work / "lib.vive").write_text("""imports read
defaults word checked
fn a n => first(n)?
fn b n => first(n)?
fn first n =>
  let row:u8[2] = ..0
  byte_test(row[..n])?
""")
    for i, expr in enumerate(("row[0] +% 1", "row[0] +% 2", "row.len")):
        (work / "read.vive").write_text(f"defaults word checked\nfn byte_test row:bytes => {expr}\n")
        planned, files = emit(work, "cache")
        if i == 1:
            assert len(planned) == 1
        if i == 2:
            # The reader can no longer refuse. Its callers need the new boundary.
            assert len(planned) > 1
        assert files == emit(work, f"fresh{i}")[1]


def fixed_windows(work):
    (work / "vive.toml").write_text('[package]\nname="windows"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\ntotal="vive_total"\n')
    source = """places: word
fn total n, values:view<word> =>
  sum = 0
  for i in ..{limit}
    sum +%= values[i]
  sum
fn first n =>
  let row:word[4]
  array.fill row n
  if n == 1 return total(n, row[..2])?
  return total(n, row[..{width}])?
"""
    edits = [("values.len", "4"), ("n", "4"), ("values.len", "n"), ("values.len", "4")]
    for i, (limit, width) in enumerate(edits):
        (work / "lib.vive").write_text(source.format(limit=limit, width=width))
        plan = build(work, f"window{i}")
        lib = ctypes.CDLL(plan["output"])
        fixed = limit == "values.len" and width == "4"
        assert value(lib, "first", 1) == (True, 2 if limit == "values.len" else 1)
        assert value(lib, "first", 2) == (True, 8 if fixed else 4)
        assert value(lib, "first", 5) == ((True, 20) if fixed else (False, 99))
        assert bool(plan["imported_bodies"]["vive_first"]) == fixed


def narrow_results(work):
    (work / "vive.toml").write_text('[package]\nname="widths"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    body = """defaults word checked
fn advance(n:u16) -> next:u16 = n + {step}
fn compact n -> value:u8
  u8.from_word value n ?
fn first n -> out
  next = advance(u16(n))?
  return word(compact(word(next))?)
fn other n -> out
  next = advance(u16(n))?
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
    (work / "vive.toml").write_text('[package]\nname="tuple"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    body = """places: word
fn valid n
  guard n <= {limit}
fn split n -> lo hi
  {guard}
  if n < 128 return n, 0
  return n & 127, n >> 7
fn first n -> x
  valid(n)?
  x x = split(n)?
fn other n -> x
  valid(n)?
  lo hi = split(n)?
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
    (work / "vive.toml").write_text('[package]\nname="paths"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    source = """places: word
fn choose edit n -> result
  if n < 5
    result = n +% 1
  else
    {arm}
fn first val n -> out
  chosen = choose(edit n)?
  return n +% chosen
fn other val n -> out = choose(edit n)?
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
    (work / "vive.toml").write_text('[package]\nname="flags"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    source = """places: word
private fn marked n -> bit = (n & 31) > {bound}
fn first n -> out
  let bit
  call marked n bit -> check, check
  check:
  if bit return n
  return 42
fn other n -> out
  value = marked(n)?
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
    (work / "vive.toml").write_text('[package]\nname="words"\nversion="1"\n'
                                    '[exports]\nstamp="vive_stamp"\n')
    source = """places: word
private fn marked x -> value
  {bits} = x & 15
  select.eq value {bits} 0 {choice} x
fn stamp edit dst:mutbytes src:bytes
  for i, x in src.u16be
    x = marked(x)?
    dst.u16le[i * 2] = x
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


def resident_transfers(work):
    (work / "vive.toml").write_text('[package]\nname="edits"\nversion="1"\nsources=["lib.vive","put.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nfull="vive_full"\n')
    (work / "lib.vive").write_text("""import put.vive
family Append(name, size)
  fn name(x:word) -> result:word
    let rows:buffer<buffer<word>>, row:buffer<word>
    buffer.init rows size ?
    using rows
    buffer.init row x ?
    if try invoke push(rows, row)
      return rows.len
    count = row.capacity
    drop row
    return count
instantiate Append(first, 1)
instantiate Append(full, 0)
""")
    # The signature, ownership effects and refusal remain the same. Adding
    # a guard must invalidate the primitive used by both previous callers.
    for i, guard in enumerate(("  guard rows.len > 0\n", "", "  guard rows.capacity > 1\n")):
        (work / "put.vive").write_text("fn push<T>(edit rows:buffer<T>, take row:T) ! row\n"
                                       + guard + "  buffer.put rows row ?\n")
        plan = build(work, f"push{i}")
        lib = ctypes.CDLL(plan["output"])
        assert value(lib, "first", 7) == (True, 7 if guard else 1)
        assert value(lib, "full", 2) == (True, 2)
        assert bool(plan["imported_bodies"]["vive_first"]) == (not guard)


def store_workers(work):
    (work / "vive.toml").write_text('[package]\nname="store"\nversion="1"\n'
                                     '[exports]\nuse="vive_use"\n[native]\ninline=["vive_use"]\n')
    src = work / "lib.vive"
    body = """fn amount(n:word) -> out:word = n + 1
private fn adjust(edit rows:slots<word>, n:word) -> out:word
  slots.reserve rows n ?
  return amount(n)?
fn use(edit rows:slots<word>, n:word) -> out:word = adjust(edit rows, n)?
"""
    src.write_text(body)
    emit(work, "warm")
    # Keep the header's import policy after editing a shared callee.
    # Removing the last mutation can move the helper back into the header.
    edited = body.replace("+ 1", "+ 2")
    for i, change in enumerate((edited, edited.replace("slots.reserve rows n ?", "guard n <= rows.len"))):
        src.write_text(change)
        assert emit(work, "warm")[1] == emit(work, f"fresh{i}")[1]


def table_comparisons(work):
    (work / "vive.toml").write_text('[package]\nname="table"\nversion="1"\n[exports]\n'
                                    'probe="vive_probe"\n')
    source = work / "lib.vive"
    body = """fn probe name:bytes start skip count -> out
  pos = skip
  index = start
  stop = start + count
  a b = ..0
  while index < stop
    a = name[pos]
    b = bytes_at[index]
    guard a == b
    pos += 1
    index += 1
  return index + pos + a + b
"""
    source.write_text("imports values\narithmetic wrapping\nplaces: word\n" + body)
    word = ctypes.c_uint64
    for i, (width, byte) in enumerate([("u8", 4), ("u16", 260), ("u8", 5)]):
        (work / "values.vive").write_text(f"table bytes_at {width}\n  1 2 3 {byte}\nend\n")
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
        out.write("private table other_at u8\n  8 9\nend\n")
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


def spelling_edits(work):
    (work / "vive.toml").write_text('[package]\nname="words"\nversion="1"\n[exports]\n'
                                    'probe="vive_probe"\n')
    (work / "lib.vive").write_text('imports words\nfn probe name:bytes -> tag:word = find(name)?\n')
    prefix = b"prefix_with_a_shared_center_and_tail_"
    # One moving window distinguishes the pair. A third name differing
    # at byte 24 requires the indexed search to compare two distant bytes.
    pair = [b"aaaaaaaa" + c + b"x" * 251 for c in (b"A", b"B")]
    third = pair[0][:24] + b"y" + pair[0][25:]
    # The missing length and the changed middle byte select the final
    # member's slot. Its length and full spelling must both agree.
    spaced = [b"start" + b"x" * n + b"stop" for n in (0, 1, 3, 4, 5)]
    # Move between the literal, single-candidate and colliding indexed forms.
    # Edit spellings at the same width before changing the input shape.
    groups = ([b"x", b"y"], [b"z", prefix+b"one", prefix+b"two", prefix+b"\xff\0"],
              [b"z", prefix+b"two", prefix+b"one", prefix+b"\0\xff"],
              pair, [*pair, third], spaced, [b"x", b"y"])
    missing = {b"", b"?", prefix, b"startxxstop", b"startxXxxxstop"}
    word = ctypes.c_uint64
    for i, keys in enumerate(groups):
        rows = ['codes Terms lookup find by key', '  columns key:bytes']
        for j, name in enumerate(keys):
            spelling = ''.join(f'\\x{b:02x}' for b in name)
            if name.startswith(prefix):
                split = 4 * len(prefix)
                rows.append(f'  row{j} ("{spelling[:split]}" "{spelling[split:]}")')
            else:
                rows.append(f'  row{j} "{spelling}"')
            missing.update([name, name[:-1], name+b"!"])
        (work / "words.vive").write_text("\n".join([*rows, "end", ""]))
        build(work, str(i))
        find = ctypes.CDLL(str(work / f"{i}.so")).vive_probe
        find.argtypes = (ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(word))
        find.restype = ctypes.c_bool
        for name in missing:
            tag = word(42)
            assert find(name, len(name), ctypes.byref(tag)) == (name in keys)
            assert tag.value == (keys.index(name) if name in keys else 42)


def indexed_edits(work):
    manifest = work / "vive.toml"
    manifest.write_text('[package]\nname="edits"\nversion="1"\n[exports]\n'
                        'first="vive_first"\nlast="vive_last"\n')
    source = work / "lib.vive"
    row = "record Row repr C items:array<word,2> derive copy forget\n"
    shared = """private fn increment(edit x:word)
  x +%= 1
fn first(edit row:Row)
  edit.call increment row.items 0 ?
fn last(edit row:Row)
  edit.call increment row.items 1 ?
"""
    source.write_text(row + shared)
    before = build(work, "initial")
    source.write_text(row + """private fn reset(edit x:word)
  x = 0
fn clear_first(edit row:Row)
  edit.call reset row.items 0 ?
""" + shared)
    manifest.write_text(manifest.read_text() + 'clear_first="vive_clear_first"\n')
    added = build(work, "added")
    assert set(before["objects"]).isdisjoint(added["objects"]), added


def shared_resident(work):
    (work / "vive.toml").write_text('[package]\nname="edits"\nversion="1"\n[exports]\nprobe="vive_probe"\n')
    (work / "lib.vive").write_text("""struct Row rank:word payload:word[4]
private fn first(edit rows:buffer<Row>)
  rows[0].rank = 1
fn probe(i:word) -> rank:word
  let rows:buffer<Row>
  let seed:Row = ..0
  buffer.repeat rows 2 seed ?
  using rows
  first(edit rows)?
  rows[i].rank = 8
  return rows[0].rank
""")
    # Both indices should lend a row in place, without a compaction cursor.
    _, files = emit(work, "cache")
    assert all(b"(vv_compact){" not in code for code in files.values())
    lib = ctypes.CDLL(build(work, "indexed")["output"])
    assert value(lib, "probe", 0) == (True, 8)
    assert value(lib, "probe", 1) == (True, 1)
    assert value(lib, "probe", 2) == (False, 99)


def nested_outcomes(work):
    provider = work / "arithmetic"
    provider.mkdir()
    (provider / "vive.toml").write_text('[package]\nname="arithmetic"\nversion="1"\n')
    (work / "vive.toml").write_text('[package]\nname="outcomes"\nversion="1"\n'
                                    '[dependencies]\narithmetic = {path="arithmetic"}\n'
                                    '[exports]\npair="vive_pair"\n')
    (work / "lib.vive").write_text("""import step.vive
places: word
struct Span start stop
fn advance input -> next = step(input)?
fn pair input -> left right:Span
  left = .(0 input)
  right = .(input, advance(input)?)
""")
    (work / "step.vive").write_text("fn step(n:word) -> next:word = bump(n)?\n")
    leaf = provider / "lib.vive"
    original = "fn bump(n:word) -> next:word = n +% 1\n"
    leaf.write_text(original)
    _, before = emit(work, "warm")
    # A refusal now reaches the pair through its local wrappers. The first result
    # already owns its storage, so the old successful plan cannot be reused.
    leaf.write_text("fn bump(n:word) -> next:word\n  guard n != 0\n  return n +% 1\n")
    trial = subprocess.run([driver, "package", "emit", work, "--cache", work / "warm", "-o", work / "out"],
                           capture_output=True)
    assert trial.returncode and b"'left' must be vacant" in trial.stderr, trial.stderr
    leaf.write_text(original)
    assert emit(work, "warm")[1] == before


def shared(work):
    manifest = work/"vive.toml"
    manifest.write_text('[package]\nname="edits"\nversion="1"\n[exports]\nmapped="vive_mapped"\n'
                        'a="vive_a"\nb="vive_b"\nkeyed="vive_keyed"\n')
    source = work/"lib.vive"
    original = """private proc read<T> cold in v:T copy?:T out?:word ok = copy out err =
  dup copy v
  set out 7
  return ok
end
map mapped u8 u8 identity_word
private proc identity_word in x:word ok = err =
  return ok
end
proc keyed in n:word out?:word ok = out err =
  value.hash out n
  return ok
end
proc Other in n:word out?:word ok = out err =
  add out n 1
  return ok
end
""" + "".join(f"""proc {name} in n:word out?:word ok = out err =
  locals copied:word
  call read<word> n copied out ?
  return ok
end
""" for name in ("a", "b"))
    source.write_text(original)
    initial = build(work, "cold")
    # Adding a root can renumber the shared specialization without changing either caller.
    manifest.write_text(manifest.read_text().replace('[exports]', '[exports]\nOther="vive_other"'))
    added = build(work, "added")
    assert not set(initial["optimized"]).intersection(added["optimized"]), added
    assert value(ctypes.CDLL(added["output"]), "a", 10) == (True, 7)
    source.write_text(original.replace("set out 7", "set out 8"))
    edit = build(work, "edit")
    lib = ctypes.CDLL(edit["output"])
    assert len(edit["planned"]) == 1 and edit["planned"] == edit["objects"], edit
    assert value(lib, "a", 10) == value(lib, "b", 10) == (True, 8)

    source.write_text(original.replace("dup copy v", "eq 1 0 ?\n  dup copy v"))
    refusal = build(work, "refusal")
    lib = ctypes.CDLL(refusal["output"])
    assert value(lib, "a", 10) == value(lib, "b", 10) == (False, 99)
    assert value(lib, "other", 10) == (True, 11)
    assert "vive_other" not in refusal["planned"], refusal

    # The host owns the leaf until another procedure calls it.
    leaf = source.read_text().replace("add out n 1", "add out n 2")
    source.write_text(leaf)
    edit = build(work, "leaf")
    assert edit["objects"] == ["vive_other"], edit
    assert value(ctypes.CDLL(edit["output"]), "other", 10) == (True, 12)
    # A new caller shares the existing key operation.
    source.write_text(leaf.replace("add out n 2", "value.hash out n"))
    keyed = ctypes.CDLL(build(work, "keyed")["output"])
    assert value(keyed, "other", 10) == value(lib, "keyed", 10)
    # Changing one key user should visit its callees, even if a different
    # input type is encountered first when all exports are linked together.
    keys = source.read_text().replace("proc Other in n:word", "proc Other in n:u8")
    source.write_text(keys)
    full = build(work, "two-keys")
    source.write_text(keys.replace("value.hash out n", "value.hash out n\n  add out out 1", 1))
    partial = build(work, "one-key")
    assert partial["plan_workers"] < full["plan_workers"]
    assert emit(work, "cache")[1] == emit(work, "clean")[1]
    assert value(ctypes.CDLL(partial["output"]), "keyed", 10) == (True, value(keyed, "keyed", 10)[1] + 1)
    source.write_text(leaf.replace("call read<word> n copied out ?", "call Other n out ?", 1))
    lib = ctypes.CDLL(build(work, "shared-leaf")["output"])
    assert value(lib, "a", 10) == value(lib, "other", 10) == (True, 12)


def copied_definition(work):
    (work / "vive.toml").write_text('[package]\nname="copies"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                    '[native]\nlocal=["vive_first","vive_other"]\n')
    program = """places: word
fn shift n -> word = n +% 1
fn scale n -> word = n *% 2
fn process n -> result
  total = shift(n)?
  if n == 0 fail
  return total *% 3
fn first n -> word = process(n)?
fn other n -> word = process(n)?
"""
    modified = program.replace("return total *% 3", "twice := total *% 2\n  return twice +% 1")
    # Reintroduce a previously unreachable helper with a different body.
    cases = [(program, 9), (modified, 7), (program, 9),
             (program.replace("shift(n)", "scale(n)"), 12),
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
    helpers = "fn north n -> word = n + 7\nfn south n -> word = n + 5\n"
    for idx, call in enumerate(("north(south(n)?)?", "south(north(n)?)?")):
        source.write_text("places: word\n" + helpers + "fn first n -> word = north(south(n)?)?\n" +
                          f"fn other n -> word = {call}\n")
        assert emit(work, "moved")[1] == emit(work, f"plain{idx}")[1]
        with closing(sqlite3.connect(next((work / "moved").rglob("*.sqlite")))) as db:
            terms, = db.execute("SELECT count(value) FROM artifacts WHERE kind='plan-term'").fetchone()
        if idx == 0:
            before = terms
        else:
            assert terms == before


def supplied_branch(work):
    (work / "vive.toml").write_text('[package]\nname="branch"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\ntotal="vive_total"\n')
    program = """places: word
fn select_word mode n -> word
  key = mode
  if key == 1 return n *% 2
  # Keep the fallback above the loop's import budget.
  v = n
  static for i in ..32
    v ^= i
  return v +% 3
fn first n -> word = select_word(1, n)?
fn other n -> word = select_word(n, n)?
fn total n -> result
  sum = 0
  for i in ..n
    sum += first(i)?
  return sum
"""
    # Preserve the signature and body size while changing the copied
    # selector, including a second edit that still cannot specialize.
    cases = [("mode", 3), ("n", 3), ("n", 5), ("mode", 5)]
    for i, (slot, addend) in enumerate(cases):
        source = program.replace("key = mode", "key = " + slot).replace("+% 3", f"+% {addend}")
        if i == 3:
            source = source.replace("select_word(1, n)", "select_word(2 >> 1, n)")
        (work / "lib.vive").write_text(source)
        info = build(work, f"branch{i}")
        lib = ctypes.CDLL(info["output"])
        assert value(lib, "first", 7) == (True, 14 if slot == "mode" else 7 + addend)
        assert value(lib, "other", 7) == (True, 7 + addend)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]
        assert value(lib, "total", 2) == (True, 2 if slot == "mode" else 2 + addend)
        # The copy of first inside total supplies the same literal.
        imported = info["imported_bodies"]
        first, = (name for name in imported["vive_total"] if name.endswith("first"))
        for caller in (first, "vive_total"):
            assert any("select" in name for name in imported[caller]) == (slot == "mode")
        assert not imported["vive_other"]


def loop_keys(work):
    """Two comparisons per lap can share the same key calculation."""
    (work / "vive.toml").write_text('[package]\nname="ordering"\nversion="1"\n'
                                    '[exports]\ncount="vive_count"\n[native]\nmembers="source"\n')
    program = """defaults word wrapping
fn key x shift mask keep =>
  rank = {prefix}
  static for bit in ..4
    rank = (rank << shift) | ((x >> bit) & 1)
  return (rank ^ mask) & keep
fn less(a b, shift=1, mask=3, keep=255) => key(a ..)? < key(b ..)?
fn count n -> total
  total = 0
  for i in ..n
    if less(0 i)? && less(i n)? then total += 1
"""
    # A literal prefix fits the shared expression budget. Both keys have the same ordinary price.
    for i, (prefix, expected) in enumerate([("x", 8), ("0", 3), ("x", 8)]):
        (work / "lib.vive").write_text(program.format(prefix=prefix))
        plan = build(work, f"order{i}")
        shared = any(n.endswith("_key") for n in plan["imported_bodies"]["vive_count"])
        assert shared == (prefix == "0")
        assert value(ctypes.CDLL(plan["output"]), "count", 9) == (True, expected)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]


def traversal_calls(work):
    (work / "vive.toml").write_text('[package]\nname="rows"\nversion="1"\nsources="lib op"\n'
                                   '[exports]\nscan="vive_scan"\nwalk="vive_walk"\n[native]\nmembers="source"\n')
    (work / "lib.vive").write_text("""imports op
defaults word wrapping
fn walk n mode -> total
  total = 0
  for i in ..n
    total += transform(i)
    if mode then total ^= i
fn scan n =>
  if n < 100 return walk(n 0)?
  sum = 0
  for i in ..n
    sum += i * i
  return sum
""")
    for stage, costly in enumerate((False, True, False)):
        op = "x ^ (x >> 2) ^ 7" if costly else "x ^ 7"
        (work / "op.vive").write_text(f"defaults word wrapping\nfn transform x => {op}\n")
        plan = build(work, f"steps{stage}")
        imported = any(s.endswith("_walk") for s in plan["imported_bodies"]["vive_scan"])
        assert imported != costly
        expected = sum((x ^ 7) ^ ((x >> 2) if costly else 0) for x in range(9))
        assert value(ctypes.CDLL(plan["output"]), "scan", 9) == (True, expected)



def literal_family(work):
    """A fixed shape exposes a worker and its implementation in the caller's unit."""
    (work / "vive.toml").write_text('[package]\nname="shapes"\nversion="1"\n'
                                    'sources=["lib.vive","step.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "step.vive").write_text("""defaults word wrapping
fn scaled value width =>
  result = value * width + 7
  for i in ..value
    if i >= width
      result += i * width
      result ^= value + i
  result
fn choose value width =>
  width == 4 => scaled(value width)?
  value + width
""")
    template = """imports step
defaults word wrapping
fn first value => choose(value {width})?
fn other value => {other}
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


def borrowed_queries(work):
    """Fixed keys expose a shared nested read. A dynamic key can still refuse."""
    (work / "vive.toml").write_text('[package]\nname="keys"\nversion="1"\n'
                                    'sources=["rows.vive","lib.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "rows.vive").write_text("""defaults word wrapping
struct Row left right
fn pick bits key =>
  guard key < 64
  (bits >> key) & 1
fn query row:&Row, key other =>
  other => pick(row.right key)?
  pick(row.left key)?
""")
    template = """imports rows
defaults word wrapping
fn first x =>
  row := Row(x, x + 1)
  a = query(&row, 0, 0)?
  b = query(&row, 1, 0)?
  c = query(&row, {args})?
  a + b * 2 + c * 4
fn other x => pick(x 0)?
"""
    for i, fixed in enumerate((True, False, True)):
        source = template.format(args="2, 1" if fixed else "x, x")
        (work / "lib.vive").write_text(source)
        plan = build(work, f"keys{i}")
        lib = ctypes.CDLL(plan["output"])
        assert value(lib, "first", 3) == (True, 7 if fixed else 3)
        assert value(lib, "first", 64) == ((True, 0) if fixed else (False, 99))
        assert len(plan["imported_bodies"]["vive_first"]) == (2 if fixed else 0)
        assert emit(work, "warm")[1] == emit(work, f"cold{i}")[1]


def guarded_scalar(work):
    """Fixed and dynamic callers can share a checked word algorithm."""
    (work / "vive.toml").write_text('[package]\nname="pitch"\nversion="1"\n'
                                    '[exports]\nspread="vive_spread"\nlookup="vive_lookup"\n'
                                    '[dependencies]\nstd={modules="bit_unpack"}\n')
    (work / "lib.vive").write_text("""defaults word wrapping
fn spread src:bytes, edit dst:mutbytes, count
  guard count <= src.len / 8 && count <= dst.len / 8
  for i in ..count
    x = src.u64le[8 * i]
    dst.u64le[8 * i] = bits_spread_lanes(x 5)?
fn lookup x width => bits_spread_lanes(x width)?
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
    (work / "vive.toml").write_text('[package]\nname="masks"\nversion="1"\n[exports]\nboth="vive_both"\n')
    program = """places: word
fn repeating key fallback -> result
  width = if key == 1 then 1 else FIELD
  period = (1 << (width *% 2)) -% 1
  mask = (word.max / period) *% ((1 << width) -% 1)
  return mask & INPUT
fn both n -> result = (n & repeating(1, n)?) ^ repeating(2, n)?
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


def loop(work):
    (work/"vive.toml").write_text('[package]\nname="sum"\nversion="1"\n[exports]\ntotal="vive_total"\n')
    source = work/"lib.vive"
    original = """places: word
fn total n -> result
  sum = 0
  for i in 0..n
    sum += delta(i)?
  return sum
proc delta in n:word out?:word ok = out err =
  set out n
"""
    for size, step in ((64, 1), (64, 2), (1, 1)):
        source.write_text(original + f"  add out out {step}\n" * size + "  return ok\nend\n")
        result = build(work, f"loop{size}_{step}")
        if step == 2:
            assert len(result["planned"]) == 1, result
        assert any(result["imported_bodies"].values()) == (size == 1)
        report = json.loads(subprocess.check_output(
            [driver, "package", "loops", work, "--cache", work/"cache", "--entry", "total"]))
        caller = next(unit for unit in report["units"].values() if unit["profiles"])
        callees = caller["imports"] if size == 1 else caller["calls"]
        assert any(report["sources"][name]["name"] == "delta" for name in callees)
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, 10 + step * size * 5)

    manifest = work / "vive.toml"
    config = manifest.read_text()
    for selector in ("lib.vive", "lib.vive#delta"):
        manifest.write_text(config + f'[native]\nseparate=["{selector}"]\n')
        report = json.loads(subprocess.check_output(
            [driver, "package", "loops", work, "--cache", work/"cache", "--entry", "total"]))
        caller = next(unit for unit in report["units"].values() if unit["profiles"])
        if selector == "lib.vive":
            assert caller["imports"] and "separateCalls" not in caller
        else:
            assert list(caller["separateCalls"].values()) == [selector]
    manifest.write_text(config)

    # Making offsets constant changes the import cost at the same graph size.
    prefix = original.replace("  set out n", "  locals seed:word offset:word\n  set out n")
    steps = "".join(f"  add offset seed {i}\n  add out out offset\n" for i in range(1, 13))
    for base, expected in (("n", 580), ("0", 460)):
        source.write_text(prefix + f"  add seed {base} 1\n" + steps + "  return ok\nend\n")
        result = build(work, "offset-" + base)
        assert any(result["imported_bodies"].values()) == (base == "0")
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, expected)

    nested = original.replace("fn total", """fn total n -> result
  sum = 0
  for i in 0..n
    sum += row(i)?
    sum += i * i
  return sum
fn row""")
    # Move the input copy across the branch without changing body size.
    # Only the entry seed is unconditional. The private edit must replan row.
    for seed, fallback, imported, expected in (("n", "7", True, 65), ("7", "n", False, 57)):
        choose = f"  set out {seed}\n  eq n 0 else advance\n  set out {fallback}\nadvance:"
        source.write_text(nested.replace("  set out n", choose) + "  add out out 1\n" * 15 + "  return ok\nend\n")
        result = build(work, "seed-" + seed)
        assert any(result["imported_bodies"].values()) == imported
        assert value(ctypes.CDLL(result["output"]), "total", 3) == (True, expected)

    # The row fits alone. The smaller group fits once the planner discounts
    # the local copies and cleanup introduced by the source loop and call.
    # Once both bodies fit in total, the standalone row is unreachable.
    for size, expected in ((17, [1]), (12, [2])):
        source.write_text(nested + "  add out out 1\n" * size + "  return ok\nend\n")
        result = build(work, f"nested{size}")
        groups = sorted(len(v) for v in result["imported_bodies"].values() if v)
        assert groups == expected, result
        assert value(ctypes.CDLL(result["output"]), "total", 5) == (True, 40 + 10 * size)


def checkouts(work):
    # Same public symbols, different implementation, one shared cache.
    other = work / "other"
    other.mkdir()
    (other / "vive.toml").write_text((work / "vive.toml").read_text())
    (other / "lib.vive").write_text((work / "lib.vive").read_text().replace("add out out 1", "add out out 2"))
    cache = work / "checkout-cache"

    def emit(project, dest="generated", *opts):
        return json.loads(subprocess.check_output([driver, "package", "emit", project,
                          "--cache", cache, "-o", project/dest, *opts]))

    fork = work / "fork"
    fork.mkdir()
    for name in ("vive.toml", "lib.vive"):
        (fork/name).write_bytes((other/name).read_bytes())
    cold = emit(work, "cold", "--reuse-from", fork)
    assert cold["seed_status"] == "missing" and not list(cache.rglob("*.sqlite"))
    emit(work)
    # Keep a write open while another checkout builds and reads the seed.
    # The trial must see the committed snapshot, including the old helper.
    with closing(sqlite3.connect(next(cache.rglob("*.sqlite")))) as writer, ThreadPoolExecutor() as pool:
        writer.execute("BEGIN IMMEDIATE")
        writer.execute("DELETE FROM artifacts")
        first, second = pool.map(emit, (other, other), ("generated", "copy"))
        variant = emit(other, "trial", "--reuse-from", work)
        saved = emit(fork, "generated", "--seed-from", work)
        writer.rollback()
    assert saved["seed_status"] == "copied" and saved["checked"] == ["delta"]
    leaf = emit(other, "leaf", "--reuse-from", fork)
    assert not leaf["admitted_packages"] and not leaf["checked"] and not leaf["optimized"]
    assert not emit(fork, "repeat", "--seed-from", work)["checked"]
    assert first["units"] == second["units"]
    assert variant["checked"] == ["delta"] and variant["reused"]
    assert str(other / "lib.vive") in variant["sources"] and str(work / "lib.vive") not in variant["sources"]
    for path in [*first["units"], "package.h"]:
        expected = (other/"generated"/path).read_bytes()
        assert expected == (other/"copy"/path).read_bytes() == (other/"trial"/path).read_bytes()
        assert expected == (fork/"generated"/path).read_bytes() == (other/"leaf"/path).read_bytes()
    for project in (work, other):
        assert not emit(project)["optimized"]

    # Matching files on disk cannot revive a stale admission.
    (fork / "lib.vive").write_bytes((work / "lib.vive").read_bytes())
    assert emit(work, "stale", "--reuse-from", fork)["checked"] == ["delta"]

    # A family keeps the location of its definition across successive copies.
    base, branch, child = (work / n for n in ("base", "branch", "child"))
    for d in (base, branch, child):
        d.mkdir()
        (d/"vive.toml").write_text('[package]\nname="score"\nversion="1"\n[exports]\nscore="vive_score"\n')
        (d/"lib.vive").write_text("import family.vive\ninstantiate Pick(score)\n")
        (d/"family.vive").write_text("family Pick(name)\n  fn {name}(x:word) -> out:word\n    guard x != 0\n    return x +% 1\n")
    emit(base)
    for src, dst in ((base, branch), (branch, child)):
        copied = emit(dst, "generated", "--seed-from", src)
        assert not copied["admitted_packages"] and str(dst/"family.vive") in copied["sources"]
    debug = emit(child, "debug", "--debug-info")
    assert any(f'#line 3 "{child / "family.vive"}"' in (child/"debug"/unit).read_text() for unit in debug["units"])

    # Nested checkouts share a writable cache only through an explicit key.
    for d in (base, branch, child):
        (d / "src").mkdir()
        for filename in ("lib.vive", "family.vive"):
            (d / filename).rename(d / "src" / filename)
        manifest = d / "vive.toml"
        manifest.write_text(manifest.read_text().replace("[exports]", 'sources=["src/lib.vive"]\n[exports]'))
    emit(base)
    named = ("--cache-key", "edits")
    shared = emit(branch, "shared", *named, "--seed-from", base)
    assert shared["seed_status"] == "copied" and not shared["admitted_packages"]
    for d in (branch, child):
        family = d / "src/family.vive"
        family.write_text(family.read_text().replace("x +% 1", "x +% 2"))
        r = emit(d, "shared", *named)
        assert r["cache_entry"] == shared["cache_entry"]
        assert bool(r["checked"]) == (d == branch)
        assert str(family) in r["sources"]
    # Redirecting a directory or its contents can preserve every file stamp.
    for d in (child, branch):
        emit(d, "shared", *named)
        src, actual = d / "src", d / "actual"
        src.rename(actual)
        if d == child:
            src.symlink_to(actual)
        else:
            src.mkdir()
            for f in actual.iterdir():
                (src / f.name).symlink_to(f)
        redirected = emit(d, "shared", *named)
        assert str(actual / "family.vive") in redirected["sources"]

    # A relative C include can differ even when the Vive files are identical.
    before = shutil.copytree(Path(__file__).with_name("header"), work / "before")
    after = shutil.copytree(before, work / "after")
    provider = after / "catalog.h"
    provider.write_text(provider.read_text().replace("return x;", "return -x;"))
    cmd = [driver, "package", "build"]
    subprocess.check_output([*cmd, before, "--cache", cache])
    trial = json.loads(subprocess.check_output([*cmd, after, "--cache", cache, "--reuse-from", before,
                                                "-o", work / "trial.so"]))
    assert trial["seed_status"] == "read" and trial["objects"] and trial["linked"]
    assert value(ctypes.CDLL(trial["output"]), "echo", 0) == (True, 1 << 63)
    built = json.loads(subprocess.check_output([*cmd, after, "--cache", cache, "--seed-from", before]))
    assert built["seed_status"] == "copied" and not built["checked"]
    assert value(ctypes.CDLL(built["output"]), "echo", 0) == (True, 1 << 63)


def report_sites(work):
    (work/"vive.toml").write_text('[package]\nname="sites"\nversion="1"\n[exports]\ntotal="vive_total"\nread="vive_read"\n')
    original = """places: word
fn total n -> result
  sum = 0
  for i in 0..n
    sum += i
  return sum
proc read in data:bytes index:word out?:word ok = out err =
  bytes.read out data index u32le ?
  return ok
end
"""
    source = work/"lib.vive"
    cache, emitted = work/"cache", work/"c"

    def regions():
        report = json.loads(subprocess.check_output([driver, "package", "loops", work, "--cache", cache]))
        return {r["location"] for p in report["units"]["vive_total"]["profiles"] for r in p["plan"]["regions"]}

    def bounds():
        subprocess.check_output([driver, "build", work, "--cache", cache, "--emit-dir", emitted, "-o", work/"sites.so"])
        return {r["location"] for r in json.loads((emitted/"bounds.json").read_text())}

    source.write_text(original)
    assert regions() == {"sites@1/lib.vive:4"}
    assert bounds() == {"sites@1/lib.vive:8"}
    source.write_text("\n" * 7 + original)
    assert regions() == {"sites@1/lib.vive:11"}
    source.write_text("\n" * 2 + original)
    assert bounds() == {"sites@1/lib.vive:10"}


def linked_choices(work):
    (work / "vive.toml").write_text('[package]\nname="choices"\nversion="1"\n[exports]\n'
                                    'route="vive_route"\npaint="vive_paint"\ninvert="vive_invert"\n')
    source = """places: word
fn paint edit dst:mutbytes src:bytes count
  for i in ..count
    dst.u8[i] = src.u8[i]
fn invert edit dst:mutbytes src:bytes count
  for i in ..count
    dst.u8[i] = src.u8[i] ^ {mask}
fn route edit dst:mutbytes {src} count code
  if code == 21
    paint(..)?
    return
  if code == 23
    invert(..)?
    return
  fail
"""
    # A worker edit changes its partial result. A mutable argument then
    # requires a fresh read-only descriptor in the router.
    for i, (src, mask) in enumerate([("src:bytes", 255), ("src:bytes", 127), ("edit src:mutbytes", 127)]):
        (work / "lib.vive").write_text(source.format(src=src, mask=mask))
        route = ctypes.CDLL(build(work, f"choices{i}")["output"]).vive_route
        span = (ctypes.c_void_p, ctypes.c_size_t)
        route.argtypes = span + span + (ctypes.c_uint64, ctypes.c_uint64)
        route.restype = ctypes.c_bool
        data = ctypes.create_string_buffer(b"\x73\x25")
        for code, count, ok, expected in (
            (21, 2, True, b"\x73\x25x"),
            (23, 3, False, bytes((0x73 ^ mask, 0x25 ^ mask, 120))),
            (22, 2, False, b"xxx"),
            (20, 2, False, b"xxx"),
            (2**64 - 1, 2, False, b"xxx"),
        ):
            dst = ctypes.create_string_buffer(b"xxx", 3)
            assert route(dst, 3, data, 2, count, code) == ok
            assert dst.raw == expected
        files = emit(work, "warm")[1]
        assert files == emit(work, f"cold{i}")[1]
        if i == 2:
            assert any(b"VV_LITERAL(vv_bytes)" in body for body in files.values())


def captured_choice(work):
    (work / "vive.toml").write_text('[package]\nname="captured"\nversion="1"\n[exports]\n'
                                    'blend="vive_blend"\nadd_row="vive_sum"\nxor_row="vive_xor"\n'
                                    '[native]\nseparate=["lib.vive#choose"]\n')
    (work / "lib.vive").write_text("""places: word
fn add_row cold edit dst:mutbytes i a b c d e f
  dst.u8[i] = a + b + c + d + e + f
fn xor_row cold edit dst:mutbytes i a b c d e f
  dst.u8[i] = a ^ b ^ c ^ d ^ e ^ f
fn choose edit dst:mutbytes i code a b c d e f
  if code == 0
    add_row(..)?
    return
  if code == 1
    xor_row(..)?
    return
fn blend edit dst:mutbytes code a b c d e f
  for i in ..2
    choose(..)?
""")
    # The repeated call supplies a fresh index and captures the operands.
    blend = ctypes.CDLL(build(work, "captured")["output"]).vive_blend
    blend.argtypes = (ctypes.c_void_p, ctypes.c_size_t) + (ctypes.c_uint64,) * 7
    blend.restype = ctypes.c_bool
    dst = ctypes.create_string_buffer(2)
    assert blend(dst, 2, 0, *range(6)) and dst.raw == b"\x0f\x0f"
    assert not blend(dst, 1, 1, *range(6)) and dst.raw == b"\x01\x0f"


def prepared_group(work):
    """Two linked workers share an object. Change the second frame independently."""
    (work / "vive.toml").write_text("""[package]
name = "steps"
version = "1"
[exports]
run = "vive_run"
[native]
local = ["vive_run"]
separate = ["lib.vive#one two"]
together = ["lib.vive#one two"]
""")
    source = """defaults word wrapping
private fn one(edit sum:word, i a b c d e f g h:word)
  guard i < 12
  sum += i + a + b + c + d + e + f + g + h
  return
private fn two(edit sum:word, i a b c d e f g h:word)
  guard i < 9
  sum += 2*(i + a + b + c + d + e + f + g + h)
  return
fn run n a b c d e f g h -> result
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

    # An edit can introduce a different floating-point mode into one member.
    (work / "lib.vive").write_text(source.replace("sum += 2*(i", "v := f32(i) + f32(i)\n  sum += 2*(v.bits"))
    bad = subprocess.run([driver, "package", "emit", work, "--cache", work / "warm", "-o", work / "out"],
                         capture_output=True, text=True)
    assert bad.returncode and "floating-point modes" in bad.stderr, bad.stderr


def grouped_workers(work):
    manifest, source = work / "vive.toml", work / "lib.vive"
    config = ('[package]\nname="readers"\nversion="1"\n'
              '[[exports]]\nprocedures="first indexed"\n'
              '[native]\nlocal=["lib.vive#first indexed"]\n')
    body = """places: word
fn first src:bytes i -> n
  n = fetch(src, 0)?
  return i +% n
fn indexed src:bytes i -> n = fetch(src, i)?
private fetch src:bytes i -> n = src.u8[i] ^ {mask}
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


def shared_targets(work):
    (work / "vive.toml").write_text('[package]\nname="targets"\nversion="1"\n'
                                    '[exports]\nanswer="vive_program"\n[bin]\nanswer="answer"\n')
    source, binary = work / "lib.vive", work / "answer"
    args = [work, "--cache", work / "cache"]
    program = [driver, "build", *args, "--bin", "answer", "-o", binary]
    library = [driver, "build", *args, "--kind", "static", "-o", work / "lib.a"]
    source.write_text("fn answer() -> status:word = 27\n")
    subprocess.check_output(library)
    assert not json.loads(subprocess.check_output(program))["optimized"]
    # Inspecting loops updates the library plan without rendering its new body.
    source.write_text("fn answer() -> status:word = 37\n")
    subprocess.check_output([driver, "package", "loops", *args])
    subprocess.check_output(program)
    assert subprocess.run([binary]).returncode == 37
    # Two link targets can use the same local indices for different definitions.
    source.write_text("fn answer() -> status:word = 43\n")
    subprocess.check_output(library)
    source.write_text("fn answer() -> status:word = 51\n")
    subprocess.check_output(program)
    assert subprocess.run([binary]).returncode == 51


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-repeated-") as tmp:
        repeated_calls(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-grouped-") as tmp:
        grouped_workers(Path(tmp))
        prepared_group(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-service-") as tmp:
        service_edits(Path(tmp))
    with tempfile.TemporaryDirectory() as tmp:
        image_ownership(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-choices-") as tmp:
        linked_choices(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-capture-") as tmp:
        captured_choice(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-layout-") as tmp:
        layout_only(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-fields-") as tmp:
        field_locations(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-transfer-") as tmp:
        projected_fields(Path(tmp))
        transparent_transfers(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-literal-transfer-") as tmp:
        literal_transfers(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-scalar-") as tmp:
        scalar_expressions(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-refusals-") as tmp:
        refusal_results(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-lengths-") as tmp:
        length_expressions(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-separate-view-") as tmp:
        separate_view(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-windows-") as tmp:
        fixed_windows(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-tuples-") as tmp:
        tuple_results(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-widths-") as tmp:
        narrow_results(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-paths-") as tmp:
        scalar_paths(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-tests-") as tmp:
        scalar_conditions(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-stored-") as tmp:
        scalar_stores(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-resident-") as tmp:
        resident_transfers(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-header-") as tmp:
        store_workers(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-table-") as tmp:
        table_comparisons(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-spelling-") as tmp:
        spelling_edits(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-indexed-") as tmp:
        indexed_edits(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-rows-") as tmp:
        shared_resident(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-copied-") as tmp:
        copied_definition(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-branch-") as tmp:
        supplied_branch(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-loop-keys-") as tmp:
        loop_keys(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-traversal-") as tmp:
        traversal_calls(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-family-") as tmp:
        literal_family(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-query-") as tmp:
        borrowed_queries(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-scalar-path-") as tmp:
        guarded_scalar(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-literal-") as tmp:
        literal_division(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-outcomes-") as tmp:
        nested_outcomes(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-toolchain-") as tmp:
        toolchain_edits(Path(tmp))
    with tempfile.TemporaryDirectory(prefix="vive-edit-") as tmp:
        shared(Path(tmp))
        loop(Path(tmp))
        checkouts(Path(tmp))
        report_sites(Path(tmp))
        shared_targets(Path(tmp))
    print("Shared specialization, propagated refusal and changed loop imports passed.")
