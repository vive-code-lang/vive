"""Rebuild selected workers, services and queries after source edits."""
import ctypes
import json
import subprocess

from check import run
from edit_plans import build, driver, emit, value


def service_edits(work):
    """Render a shared table under one policy from a recent plan and from disk."""
    import sys
    from contextlib import nullcontext, redirect_stdout
    from io import StringIO
    from unittest.mock import patch
    with patch.object(sys, "path", [str(driver.parent), *sys.path]):
        from core.tools.packages import build as package_driver, toolchain

    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\npigment="vive_pigment"\n'
                                     '[native]\nseparate=["step.vive#shade"]\n')
    caller = '''import "step.vive" (step, shade)
pub fn first(n:word) -> x:word => step(n)?
pub fn other(n:word) -> x:word => n +% 4
fn tint(edit key:word)
  tabulate u8 16
  i := key
  if i >= {limit} fail
  key = shade(i)?
pub fn pigment(i:word):word
  v := i
  tint(edit v)?
  return v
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
                step = f"pub fn step(n:word) -> x:word\n  tabulate 16\n  return n +% {delta}\n"
                (work / "step.vive").write_text(step + f"pub fn shade(i:word) -> x:word => i +% {delta}\n")
                output = work / f"step{delta}.so"
                with redirect_stdout(StringIO()) as result:
                    assert not package_driver.main(["build", str(work), "--cache", str(work/"cache"), "-o", str(output)])
                objects = json.loads(result.getvalue())["objects"]
                # Only the fallback outside the table needs a native shade worker.
                workers = set(objects) - {"vive_first", "vive_other", "vive_pigment"}
                assert len(workers) == (1 if limit > 16 else 0)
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
    tuning = work / "tuning.rsp"
    tuning.write_text("-mtune=native")
    with patch.object(toolchain, "boot_session", side_effect=["one", "one", "two"]):
        for rebuild in (True, False, True):
            with redirect_stdout(StringIO()) as result:
                assert not package_driver.main([*args, f"--cflag=@{tuning}"])
            report = json.loads(result.getvalue())
            assert bool(report["objects"]) == report["linked"] == rebuild
            assert not report["checked"] and not report["plan_rebuilt"]

    # The outer table's 16 valid rows exercise only part of its helper.
    (work / "lib.vive").write_text(caller.format(limit=16))
    (work / "step.vive").write_text(step + "pub fn shade(i:word) -> x:word\n  tabulate 17\n  guard i < 16\n  return i\n")
    failed = subprocess.run([driver, "build", work, "--cache", work/"cache", "-o", work/"bad.so"],
                            capture_output=True, text=True)
    assert failed.returncode and "'shade'[16]: initializer refused" in failed.stderr, failed.stderr


def borrowed_queries(work):
    """Fixed keys expose a shared nested read. A dynamic key can still refuse."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="keys"\nversion="1"\n'
                                    'sources=["rows.vive","lib.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nother="vive_other"\n')
    (work / "rows.vive").write_text("""places: word
arithmetic wrapping
pub record Row repr C left right derive copy forget
pub fn pick(bits key):word
  guard key < 64
  return (bits >> key) & 1
pub fn query(row:&Row, key other):word
  if other != 0 return pick(row.right, key)?
  return pick(row.left, key)?
""")
    template = """import "rows.vive" (Row, pick, query)
places: word
arithmetic wrapping
pub fn first(x):word
  row := Row(x, x + 1)
  a := query(&row, 0, 0)?
  b := query(&row, 1, 0)?
  c := query(&row, {args})?
  return a + b * 2 + c * 4
pub fn other(x):word => pick(x, 0)?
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


def linked_choices(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="choices"\nversion="1"\n[exports]\n'
                                    'route="vive_route"\npaint="vive_paint"\ninvert="vive_invert"\n')
    source = """places: word
pub fn paint(edit dst:mutbytes, src:bytes, count)
  for i in ..count
    dst.u8[i] = src.u8[i]
pub fn invert(edit dst:mutbytes, src:bytes, count)
  for i in ..count
    dst.u8[i] = src.u8[i] ^ {mask}
pub fn route(edit dst:mutbytes, {src}, count code)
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
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="captured"\nversion="1"\n[exports]\n'
                                    'blend="vive_blend"\nadd_row="vive_sum"\nxor_row="vive_xor"\n'
                                    '[native]\nseparate=["lib.vive#choose"]\n')
    (work / "lib.vive").write_text("""places: word
pub fn add_row cold(edit dst:mutbytes, i a b c d e f)
  dst.u8[i] = a + b + c + d + e + f
pub fn xor_row cold(edit dst:mutbytes, i a b c d e f)
  dst.u8[i] = a ^ b ^ c ^ d ^ e ^ f
pub fn choose(edit dst:mutbytes, i code a b c d e f)
  if code == 0
    add_row(..)?
    return
  if code == 1
    xor_row(..)?
    return
pub fn blend(edit dst:mutbytes, code a b c d e f)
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


if __name__ == "__main__":
    run(service_edits)
    run(linked_choices)
    run(captured_choice)
    run(borrowed_queries)
