"""Run with the installed wheel's Python, using -I and any working directory."""
import ctypes as C
from importlib.metadata import version
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import traceback
import zlib

import vive
from vive.ffi import Bindings, Reader, View

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "core/tests/integration"
CC = os.environ.get("CC", "clang")
Word = C.c_uint64


def check_wheel():
    release = tomllib.loads((ROOT / "core/lakefile.toml").read_text())["version"]
    edition = json.loads((ROOT / "docs/spec/compatibility.json").read_text())["edition"]
    revision = (vive.runtime.parent / "revision").read_text().strip()
    assert re.fullmatch("[0-9a-f]{40}", revision), revision
    installed = version("vive-compiler")
    draft = edition.rsplit(".", 1)[1]
    optimized = installed == f"{release}.dev{draft}+g{revision}"
    if not optimized:
        prefix = f"{release}.dev0+g{revision}.wip"
        assert re.fullmatch(re.escape(prefix) + "[0-9a-f]{32}", installed), installed
    return release, revision, optimized


def check_locked(work, release, revision):
    project = work / "calculator"
    project.mkdir()
    manifest = project / "vive.toml"
    spec = f'''[package]
language = "1"
min_compiler = "{release}"
name = "calculator"
version = "1"
[dependencies]
std = {{ modules = ["ascii"] }}
[bin]
answer = "answer"
[test]
decimal = "decimal"
'''
    manifest.write_text(spec)
    (project / "lib.vive").write_text('''import std.ascii (ascii_decimal)
pub fn answer():word => ascii_decimal("42", 255)
pub fn decimal()
  guard answer() == 42
''')
    env = dict(os.environ, XDG_CACHE_HOME=str(project / "cache"), VIVE_PACKAGE_CORE=str(work / "missing compiler"))

    def command(action, *options, error=None):
        proc = subprocess.run([sys.executable, "-I", "-m", "vive", action, project, *options],
                              cwd=work, env=env, capture_output=True, text=True)
        if error:
            assert proc.returncode == 1 and error in proc.stderr, proc
        else:
            assert proc.returncode == 0, proc
        return proc

    selected = json.loads(command("deps").stdout)
    std, root = selected
    assert std["sdk"] and std["revision"] == revision and std["features"] == ["ascii"]
    assert root["dependencies"] == [std["package"]]
    command("lock")
    lock = project / "vive.lock"
    assert json.loads(lock.read_text()) == selected
    command("check", "--locked")
    product = json.loads(command("build", "--locked").stdout)["output"]
    assert subprocess.run([product]).returncode == 42
    assert "decimal: exit 0" in command("test", "--locked").stderr

    prefix, patch = release.rsplit(".", 1)
    future = f"{prefix}.{int(patch) + 1}"
    manifest.write_text(spec.replace(release, future))
    command("check", "--locked", error=f"requires Vive {future} or later, found {release}.")
    manifest.write_text(spec.replace(release, version("vive-compiler")))
    command("check", "--locked", error="min_compiler must name a 1.x release")

    # The same source and warm cache cannot bypass a changed selection.
    manifest.write_text(spec.replace('["ascii"]', '["ascii", "utf8"]'))
    changed = json.loads(command("deps").stdout)
    assert changed[0]["features"] == ["ascii", "utf8"]
    for action in ("check", "build", "test"):
        command(action, "--locked", error="vive.lock disagrees with the selected package graph")
    assert json.loads(lock.read_text()) == selected
    command("lock")
    assert json.loads(lock.read_text()) == changed
    command("check", "--locked")


def sdk_package(work):
    sdk = shutil.copytree(vive.runtime.parent, work / "sdk")
    provider = Path("packages/adjust")
    lib = sdk / provider
    lib.mkdir(parents=True)
    (lib / "vive.toml").write_text('[package]\nlanguage = "1"\nname = "adjust"\nversion = "1"\nsources = ["adjust.vive"]\n')
    source = ("extern c noescape fn offset x:word -> y:word = offset_value value\n"
              "pub fn adjust x:word -> y:word => offset(x) + 1\n")
    header = "static inline uint64_t offset_value(uint64_t x) { return x + 2; }\n"
    (lib / "adjust.vive").write_text(source)
    (lib / "offset.h").write_text(header)
    client = work / "adjusted"
    client.mkdir()
    (client / "client.vive").write_text("import offsets (adjust)\npub fn number():word => adjust(3)\n")
    (client / "vive.toml").write_text('''[package]
language = "1"
name = "adjusted"
version = "1"
sources = ["client.vive"]

[dependencies]
offsets = { sdk = true, package = "adjust" }
std = { modules = [] }

[native]
trust = ["adjust@1/adjust.vive"]
headers = { "adjust@1/adjust.vive" = "packages/adjust/offset.h" }

[exports]
number = "vive_sample"
''')

    standard = work / "standard"
    standard.mkdir()
    revision = (sdk / "revision").read_text().strip()
    (standard / "vive.toml").write_text('[package]\nlanguage = "1"\nname = "standard"\nversion = "1"\nsources = []\n'
                                       f'[dependencies]\nstd = {{ modules = ["ascii", "utf8"], revision = "{revision}" }}\n')

    def run(action, *args, project=client):
        command = [sys.executable, "-I", sdk / "tools/packages/build.py", action, project, *args]
        compiler = sdk / vive.compiler.relative_to(vive.runtime.parent)
        return subprocess.check_output(command, env=dict(os.environ, VIVE_PACKAGE_CORE=str(compiler)))

    def sample(expected):
        result = client / f"result{expected}.so"
        run("build", "--kind", "shared", "--locked", "--cc", CC, "-o", result)
        value = Word()
        assert C.CDLL(str(result)).vive_sample(C.byref(value)) and value.value == expected

    run("lock")
    run("lock", project=standard)
    sdk = sdk.rename(work / "vive")
    for directory in (sdk / "std", sdk / provider):
        shared = directory.rename(work / directory.name)
        directory.symlink_to(shared, target_is_directory=True)
    dist, = vive.runtime.parents[1].glob("vive_compiler-*.dist-info")
    shutil.copytree(dist, work / dist.name)
    run("check", "--locked", project=standard)
    lib = sdk / provider
    sample(6)
    (lib / "adjust.vive").write_text(source.replace("+ 1", "+ 4"))
    sample(9)
    (lib / "offset.h").write_text(header.replace("+ 2", "+ 5"))
    sample(12)
    staged = work / "adjusted-c"
    report = json.loads(run("emit", "--locked", "-o", staged))
    assert {str(lib.resolve() / "adjust.vive"), str(lib / "offset.h")} <= set(report["sources"])
    # A consumer can compile the emitted provider after the SDK has moved on.
    lib.unlink()
    shutil.rmtree(work / "adjust")
    result = client / "offline.so"
    subprocess.run([CC, "-shared", "-fPIC", "-I", staged / "runtime", "-I", vive.runtime,
                    *(staged / unit for unit in report["units"]), "-o", result], check=True)
    value = Word()
    assert C.CDLL(str(result)).vive_sample(C.byref(value)) and value.value == 12
    return run


def exercise(work):
    release, revision, optimized = check_wheel()
    check_locked(work, release, revision)
    relocated = sdk_package(work)
    package = work / "packet"
    shutil.copytree(FIXTURES / "packages/mixed", package)
    # An editor can launch the wheel without activating its Python environment.
    policy = package / "policy.vive"
    original = policy.read_text()
    policy.write_text(original.replace("value != 0", "??test"))
    query = [sys.executable, "-I", "-m", "vive", "holes", policy, "--project", package,
             "--fill", "test", "value != 0"]
    checked = json.loads(subprocess.check_output(query, env=dict(os.environ, PATH="")))
    assert checked["admitted"] and checked["edits"][0]["newText"] == "value != 0"
    policy.write_text(original)
    call = [sys.executable, "-I", "-m", "vive", "package", "run", package, "--cache", work / "cache",
            "--entry", "packet.valid", "--inputs", "hex:01000000", "0"]
    env = dict(os.environ, VIVE_PACKAGE_CORE=str(work / "missing compiler"))
    assert json.loads(subprocess.check_output(call, env=env)) == {"status": "ok", "result": True}
    bad = subprocess.run([*call[:-1], "false"], env=env, capture_output=True)
    assert bad.returncode == 1 and b"S_INPUT" in bad.stderr
    # The C++ caller embeds the same export that ctypes uses by address.
    # Editing its Surface callee must rebuild the caller in the same Ninja run.
    with (package / "vive.toml").open("a") as manifest:
        manifest.write('\n[native]\nsplit_headers = true\ninline = ["vive_packet_accept"]\n')
    product = work / "packet.so"

    def build(*flags):
        return vive.build(package, product, cc=CC, cflags=flags, cache=work / "cache",
                          header=work / "packet.h")

    assert build()["objects"]
    assert build("-ffp-contract=off")["objects"]
    # Add reflection after the worker and its inline header are cached.
    with (package / "vive.toml").open("a") as manifest:
        manifest.write('signatures = "packet_api"\n')
    assert build("-ffp-contract=off")["objects"] == ["packet_api"]
    assert not build("-ffp-contract=off")["objects"]
    trial = shutil.copytree(package, work / "trial")
    replay = vive.build(trial, trial / product.name, header=trial / "packet.h",
                        cc=CC, cflags=["-ffp-contract=off"], cache=work / "cache", reuse_from=package)
    assert replay["seed_status"] == "read" and "cache_entry" not in replay
    assert not replay["linked"] and not replay["objects"]
    assert (trial / product.name).read_bytes() == product.read_bytes()
    assert (trial / "packet.h").read_bytes() == (work / "packet.h").read_bytes()
    changed = vive.build(package, trial / product.name, cc=CC, cflags=["-O0"],
                         cache=work / "cache", reuse_from=package)
    assert changed["seed_status"] == "read" and changed["objects"] and changed["linked"]
    named = vive.build(trial, trial / product.name, cache=work / "cache",
                       cc=CC, cache_key="worker", seed_from=package, cflags=["-ffp-contract=off"])
    assert named["seed_status"] == "copied" and not named["objects"]
    moved = work / "moved" / product.name
    options = ["--kind", "shared", "--cc", CC, "--cflag=-ffp-contract=off",
               "--cache", work / "cache", "--cache-key", "worker", "-o", moved]
    report = json.loads(relocated("build", *options, project=trial))
    assert report.get("cache_hit", False) == optimized
    if optimized:
        assert moved.read_bytes() == product.read_bytes()
        (work / "vive/runtime/vive_core.h").touch()
        assert json.loads(relocated("build", *options, project=trial))["objects"]
    assert (trial / product.name).read_bytes() == product.read_bytes()
    accept = Bindings(C.CDLL(str(product)), "packet_api").bind("vive_packet_accept")
    raw = bytearray([1, 0, 0, 0])
    data = (C.c_uint8 * len(raw)).from_buffer(raw)
    result = Word()
    for first, index, expected in ((1, 0, 1), (0, 0, 0), (1, 1, 0)):
        raw[0] = first
        assert accept(data, len(data), index, C.byref(result)) and result.value == expected

    queue = FIXTURES / "packages/queue"
    vive.build(queue, work / "queue.a", kind="static", cc=CC, cache=work / "cache", header=work / "queue.h")
    vive.export_package(queue, work / "headers", cache=work / "cache")
    includes = ["-I", work, "-I", work / "headers", "-I", vive.runtime]
    subprocess.run([CC, "-std=c11", *includes, "-c", queue / "frames.c", "-o", work / "frames.o"], check=True)
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", *includes,
                    *sorted(queue.glob("*.cc")), work / "frames.o", work / "queue.a",
                    "-o", work / "queue"], check=True)
    subprocess.run([work / "queue"], check=True)

    codec = work / "codec.so"
    vive.build(FIXTURES / "packages/codecs", codec, cc=CC, cache=work / "cache")
    library = C.CDLL(str(codec))
    translate = library.vive_translate
    translate.restype, translate.argtypes = C.c_bool, [C.c_void_p, C.c_size_t] * 3
    table = bytes(reversed(range(256)))
    src = C.create_string_buffer(bytes(range(66)))
    dst = C.create_string_buffer(65)
    assert translate(C.byref(src, 1), len(dst), table, len(table), dst, len(dst))
    assert dst.raw == src.raw[1:66].translate(table)
    digest = library.vive_digest
    digest.restype, digest.argtypes = C.c_bool, [C.c_char_p, C.c_size_t, Word, C.POINTER(Word)]
    data = bytes(range(251)) * 10
    src = C.create_string_buffer(data)
    for split in (511, 512, 513):
        assert digest(src, split, 0, C.byref(result))
        assert result.value == zlib.crc32(data[:split])
        tail = C.cast(C.byref(src, split), C.c_char_p)
        assert digest(tail, len(data) - split, result.value, C.byref(result))
        assert result.value == zlib.crc32(data)

    src = work / "index.vive"
    shutil.copyfile(FIXTURES / "typed_modules/std_map.vive", src)
    subprocess.run([sys.executable, "-I", "-m", "vive", "check", src], check=True)
    stage_native(work, package, trial, src)
    check_standalone(work)
    check_std_import(work / "example project")
    channel_layouts(work)
    check_replacements(work)
    retype_export(work)
    loan_results(work)
    resize_owner(work)
    package_cleanup(work)
    print("Mixed package, warm cache, borrowed bytes, C++ ownership, staged build, installed map and IEEE rows passed.")


def check_standalone(work):
    source = work / "choice.vive"
    source.write_text("pub type Count = range<0,100>\npub fn choose(first:bool, x y:Count):Count\n"
                      "  return if first then x else y\n")
    cli = [sys.executable, "-I", "-m", "vive"]
    call = [source, "--entry", "choose", "--inputs", "false", "34", "52"]
    assert json.loads(subprocess.check_output([*cli, "run", *call]))["result"] == 52
    request = dict(operation="run", path=str(source), entry="choose", observationOnly=True)
    lines = [json.dumps(dict(request, inputs=args)) for args in ([], [True, 34, 52])]
    replies = subprocess.check_output([*cli, "serve"], input="\n".join(lines) + "\n", text=True)
    bad, good = map(json.loads, replies.splitlines())
    assert bad["error"]["diagnostic"]["code"] == "S_INPUT"
    assert good["result"] == {"observation": {"status": "ok", "result": 34}}
    program = work / "choice"
    subprocess.run([*cli, "build", *call, "-o", program], check=True)
    assert json.loads(subprocess.check_output([program]))["rows"][0]["word"] == 52

    def query(*args):
        return json.loads(subprocess.check_output([*cli, *args], cwd=work))

    native = query("opt", "probe", source, "choose", "--", "false", "34", "52")
    assert native["match"] and native["reference"] == {"status": "ok", "result": 52}
    assert query("coverage", source, "--typing")["typing"]["status"] == "proved"
    assert query("coverage", source, "choose", "--waits")["status"] == "proved"
    target = [source, "--entry", "choose"]
    context = query("context", *target, "--format", "auto")
    assert context["revision"] == query("edit", "inspect", *target)["revision"]
    body = work / "body.vive"
    body.write_text("  if first return y\n  return x")
    query("edit", "apply", *target, "--expect", context["revision"], "--body-file", body)
    assert query("run", *call) == {"status": "ok", "result": 34}
    exports = work / "exports"
    query("emit-core-exports", *target, "--output-dir", exports)
    row, = json.loads((exports / "manifest.json").read_text())["entries"]
    proc, = query("core-api", exports / row["core"], "--select", row["core_entry"])["procedures"]
    assert proc["name"] == row["core_entry"]


def check_std_import(work):
    work.mkdir()
    cli = [sys.executable, "-I", "-m", "vive"]
    draft = work / "translate.vive"
    draft.write_text("import std.byte_translate (byte_lookup_rows)\npub fn convert(dst:mutbytes, src table:bytes)\n  byte_lookup_rows(\n")

    def signature(file, name, section="signatures"):
        args = [*cli, "signature", file, "--entry", name]
        info, = json.loads(subprocess.check_output(args, cwd=work))[section]
        return info

    fold = signature("std.fold", "ViewFold", "templates")
    assert fold["calls"][0]["form"] == "instantiate"
    assert signature("std.search", "lower_bound")["parameters"][0]["type"] == "span"
    info = signature(draft, "byte_lookup_rows")
    assert signature("std.byte_translate", "byte_lookup_rows")["calls"] == info["calls"]
    assert info["scope"] == "imported"
    assert info["calls"][0]["text"] == "byte_lookup_rows(src, table, width, rows, count, pitch, dst)"

    values = work / "values.vive"
    values.write_text("import std.byte_order (byte_compare as compare)\n"
                      "pub fn greatest(x y:bytes):word => max(compare(x, y), 1)\n")
    assert signature(values, "greatest")["success"][0]["type"] == "word"
    subprocess.run([*cli, "check", values], cwd=work, check=True)
    policies = work / "map.vive"
    shutil.copyfile(FIXTURES / "compatibility/1.0/map.vive", policies)

    def check_map(*target):
        for key, status, value in (("8", "ok", 1133), ("9", "err", None)):
            row = subprocess.check_output([*cli, *target, "--inputs", key], cwd=work)
            assert json.loads(row) == {"status": status, "result": value}

    check_map("run", policies, "--entry", "revise")
    manifest = work / "vive.toml"
    manifest.write_text('[package]\nlanguage="1"\nname="client"\nversion="1"\n'
                        '[dependencies]\nstd={modules=["byte_order","owned_hash_map"]}\n'
                        '[[module]]\nname="values"\nsources=["values.vive","map.vive"]\n')
    archive = work / "client.vpkg"
    subprocess.check_output([*cli, "package", "pack", work, "--body", "*", "-o", archive,
                             "--cache", work / "pack-cache"], cwd=work)
    values.unlink()
    policies.unlink()
    manifest.unlink()
    check_map("package", "run", archive, "--cache", work / "run-cache", "--entry", "values.revise")
    call = [*cli, "package", "run", archive, "--entry", "values.greatest", "--inputs", "hex:ff", "hex:00"]
    result = subprocess.check_output([*call, "--cache", work / "run-cache"], cwd=work)
    assert json.loads(result) == {"status": "ok", "result": 2}

    draft.write_text("""import std.byte_translate (byte_lookup_rows)
places: word
pub record Grid width:u8 rows count:u32 pitch
pub fn decode src table:bytes shape:&Grid dst:mutbytes
  byte_lookup_rows(src, table, shape.width, shape.rows, shape.count, shape.pitch, dst)
""")
    def shorten():
        return json.loads(subprocess.check_output(
            [sys.executable, "-I", "-m", "vive", "inspect", draft, "decode", "line:5", "--shorten"]))
    line = "byte_lookup_rows(src, table, ..shape, dst)"
    assert shorten()["shorter"]["trial"]["line"].strip() == line
    # The same edit would typecheck but read the wrong pitch.
    draft.write_text(draft.read_text().replace("shape:&Grid", "shape:&Grid pitch:word")
                     .replace("shape.pitch,", "pitch,"))
    other = shorten().get("shorter")
    assert other is None or other["trial"]["line"].strip() != line

    path = work / "bitmap.vive"
    path.write_text("import std.bit_unpack (bits_expand_msb8)\npub fn main():word => bits_expand_msb8(128)\n")

    def run(module="std.bit_unpack"):
        cli = [sys.executable, "-I", "-m", "vive"]
        reference = json.loads(subprocess.check_output([*cli, "run", path]))
        direct = [*cli, "run", module, "bits_expand_msb8", "128"]
        assert json.loads(subprocess.check_output(direct, cwd=work)) == reference
        binary = work / "bitmap"
        subprocess.run([*cli, "build", path, "-o", binary], check=True)
        assert json.loads(subprocess.check_output([binary]))["rows"][0]["word"] == reference["result"]
        return reference

    assert run() == {"status": "ok", "result": 1}
    if sys.platform.startswith("linux"):
        # A native library follows a sibling file's bundled SDK import.
        reader = work / "read.vive"
        reader.write_text('import "bitmap.vive" (main)\npub fn get() -> bits:word => main()\n')
        library = work / "lib"
        subprocess.run([sys.executable, "-I", "-m", "vive", "build-lib", reader, "--entry", "get",
                        "-o", library], check=True)
        client = work / "read.c"
        client.write_text('#include "vive_entry.h"\n'
                          "int main(void) { struct vive_entry_result r = vive_entry(); return !r.ok || r.out_bits != 1; }\n")
        subprocess.run([CC, "-I", library, client, library / "libvive.so", "-o", work / "read"], check=True)
        subprocess.run([work / "read"], check=True)
    override = work / "std" / "bit_unpack.vive"
    override.parent.mkdir(exist_ok=True)
    override.write_text("pub fn bits_expand_msb8(x:word):word => x\n")
    assert json.loads(subprocess.check_output([*cli, "run", path]))["result"] == 1
    path.write_text(path.read_text().replace("std.bit_unpack", '"std/bit_unpack.vive"'))
    assert run(override) == {"status": "ok", "result": 128}
    assert Path(signature(override, "bits_expand_msb8")["declaration"]["file"]) == override.resolve()


def channel_layouts(work):
    src = work / "channels"
    src.mkdir()
    (src / "vive.toml").write_text("""
[package]
language = "1"
name = "channels"
version = "1"
[dependencies]
std = { modules = ["native.byte_translate", "native.transpose", "native.bfloat16_rows"] }
[native]
trust = ["asm:std@1/native/byte_translate.vive", "asm:std@1/native/transpose.vive",
         "asm:std@1/native/bfloat16_rows.vive"]
signatures = "channel_api"
[exports]
separate = "vive_separate"
join_planes = "vive_join"
""")
    (src / "lib.vive").write_text("""import std.native.byte_translate (byte_lookup_rows)
import std.native.transpose (transpose_matrix)
import std.native.bfloat16_rows (f32_to_bf16_flush_pairs)
pub fn separate(src table:bytes, tmp dst:mutbytes, pixels channels:word)
  byte_lookup_rows(src, table, 1, pixels, channels, channels, tmp)
  transpose_matrix(dst, tmp, pixels, channels, pixels, channels, 1)
pub fn join_planes low high:bytes dst:mutbytes
  f32_to_bf16_flush_pairs(dst, low high 32 160)
""")
    path = work / "channels.so"
    vive.build(src, path, cc=CC, cache=work / "cache")
    api = Bindings(C.CDLL(str(path)), "channel_api")
    indices = bytes(range(256))
    table = indices[::-1]
    tmp, out = (C.create_string_buffer(256) for _ in range(2))
    assert api.bind("vive_separate")(indices, 256, table, 256, tmp, 256, out, 256, 64, 4)
    assert out.raw == b"".join(table[i::4] for i in range(4))

    # Each padded plane holds two rows. Low halves round ties to even.
    low = b"".join(((i << 16) | 0x8000).to_bytes(4, "little") for i in range(0x3f00, 0x3f48))
    high = bytes.fromhex("010080ff") * 72  # Negative signaling NaN
    assert api.bind("vive_join")(low, len(low), high, len(high), out, len(out))
    assert out.raw == b"".join((0x7fc03f00 + i + (i & 1)).to_bytes(4, "little")
                               for i in (*range(32), *range(40, 72)))


def check_replacements(work):
    # Either edit keeps a word increment. Together they narrow it to a byte.
    src = work / "price"
    src.mkdir()
    (src / "vive.toml").write_text('[package]\nlanguage="1"\nname="price"\nversion="1"\n')
    body = "# €\npub fn price(x:u8) -> due:word\n  amount:word := word(x)\n  amount += 1\n  return amount\n"
    (src / "lib.vive").write_text(body)
    edits = []
    for old, new in (("amount:word :=", "amount :="), ("word(x)", "x")):
        i = body.index(old)
        edits.append(dict(file="lib.vive", start=i, stop=i + len(old), text=new))
    plan = src / "edits.json"
    plan.write_text(json.dumps(edits))
    result = json.loads(subprocess.check_output([sys.executable, "-I", "-m", "vive", "package", "inspect",
                                                 src, "--edits", plan, "--cache", work / "cache"]))
    assert result["trials"] == [True, True] and result["selected"] == [0, 1]
    assert not result["joint"] and result["reason"]
    assert (src / "lib.vive").read_text() == body


def retype_export(work):
    class Pair(C.Structure):
        _fields_ = [("tag", C.c_uint32), ("value", Word)]

    src = work / "identity"
    src.mkdir()
    (src / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="identity"\nversion="1"\n[exports]\nsame="vive_same"\n'
        '[native]\nsignatures="identity_api"\n')
    declarations = "pub record Pair repr C tag:u32 value:word derive copy forget\n"
    types = {"vv_obj_Pair": Pair, "vv_obj_Pair *": C.POINTER(Pair)}
    for ty, value in (("word", Word(91)), ("Pair", Pair(3, 1 << 48))):
        (src / "lib.vive").write_text(declarations + f"pub fn same(x:{ty}) -> result:{ty} => x\n")
        # Different filenames let the loader retain both versions of vive_same.
        product = work / f"{ty}.so"
        vive.build(src, product, cc=CC, cache=work / "cache")
        api = Bindings(C.PyDLL(str(product)), "identity_api", types=types)
        same = api.bind("vive_same", release_gil=True)
        out = type(value)()
        assert same(value, C.byref(out)) and out.value == value.value
        if isinstance(out, Pair):
            assert out.tag == value.tag

    with (src / "vive.toml").open("a") as manifest:
        manifest.write('value_roots=["vive_same"]\nmembers="source"\n')
    (src / "value.vive").write_text(declarations)
    (src / "lib.vive").write_text('pub import "value.vive" (Pair, Pair as Cell)\n'
                                  "pub fn same(x:Pair[2]) -> result:Pair[2] => x\n")
    product = work / "typed.so"
    vive.build(src, product, cc=CC, cache=work / "cache")
    for overrides in (None, types):
        api = Bindings(C.CDLL(str(product)), "identity_api", types=overrides)
        assert api.ctype("vv_obj_Cell") is api.ctype("vv_obj_Pair")
        if overrides:
            assert api.ctype("vv_obj_Cell *") is C.POINTER(Pair)
        same = api.bind("vive_same")
        row = same.argtypes[0]()
        row.data[1] = api.ctype("vv_obj_Pair")(3, 1 << 48)
        result = same(row)
        assert result.ok and [(p.tag, p.value) for p in result.out_result.data] == [(0, 0), (3, 1 << 48)]

    with (src / "vive.toml").open("a") as manifest:
        manifest.write('trust=["identity@1/lib.vive"]\n')
    (src / "lib.vive").write_text('pub import "value.vive" (Pair, Pair as Cell)\n'
                                  "pub interface Transform\n"
                                  "  fn apply(self:&Self, x:Pair, take data:buffer<Pair>) -> out:Pair\n"
                                  "pub dynamic Port = Transform\n"
                                  "pub fn same(port:&Port, x:Pair) -> result:Pair\n"
                                  "  let data:buffer<Pair>\n"
                                  "  buffer.init data 1 ?\n"
                                  "  return port.apply(x, move data)\n")
    product = work / "transform.so"
    vive.build(src, product, cc=CC, cache=work / "cache")
    api = Bindings(C.CDLL(str(product)), "identity_api")
    cell, table = api.ctype("vv_obj_Cell"), api.ctype("vv_table_vv_obj_Port")
    apply = dict(table._fields_)["call_apply"]

    @apply
    def transform(state, x, data, out):
        data.drop(data.store)
        if x.tag == 0:
            return False
        out[0] = cell(x.tag, x.value + 1)
        return True

    assert transform.argtypes[2] is api.ctype("vv_buffer_take_Cell") is api.ctype("vv_buffer_take_Pair")
    methods = table(transform)
    port = api.ctype("vv_obj_Port")(None, C.addressof(methods))
    same = api.bind("vive_same")
    reply = same(C.byref(port), cell(3, 1 << 48))
    assert reply.ok and reply.out_result.value == (1 << 48) + 1
    assert not same(C.byref(port), cell()).ok

    (src / "lib.vive").write_text("pub fn same(x:word) -> result:word => missing_slot\n")
    try:
        vive.build(src, product, cc=CC, cache=work / "cache")
    except subprocess.CalledProcessError as error:
        assert "missing_slot" in error.stderr
        assert error.stderr.rstrip() in "".join(traceback.format_exception(error))
    else:
        raise AssertionError("an undeclared slot compiled")


def loan_results(work):
    src = work / "loans"
    src.mkdir()
    (src / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="loans"\nversion="1"\n'
        '[exports]\npacket="vive_packet"\ntrim="vive_trim"\nfind="vive_find"\n'
        'inspect_count="vive_inspect"\ntake_report="vive_report"\n'
        '[native]\nsignatures="api"\nvalue_roots=["vive_trim", "vive_find", "vive_inspect"]\n')
    example = ROOT / "surface/spec/examples/observations.vive"
    (src / "lib.vive").write_text(example.read_text() + """
pub fn trim(edit xs:mutview<u32>, i:word) -> rest:mutview<u32>@xs => xs[i..]

pub record Label repr C code:word derive copy forget
pub fn find(src:bytes, reason:&Label, at:word) -> body:bytes@src ! code:&word@reason
  code = &reason.code
  body = src[at..]
  drop(code)

pub fn inspect_count(n:word) -> item:Packet ! reason:Report
  row := Packet(n, ..0)
  if n > 255 fail Report.Hit(row)
  return row
pub fn take_report(take r:Report):word
  match r
    Hit(row) => return row.count
    Miss => return 0
""")
    product = work / "loans.so"
    vive.build(src, product, cc=CC, cache=work / "cache")
    api = Bindings(C.CDLL(str(product)), "api")
    packet = api.bind("vive_packet")
    data = (C.c_uint8 * 10)(0, 3, 65, 0, 66, 0, 0, 0, 2, 1)
    pos, body, empty = Word(), View(), View()
    assert packet(data, len(data), C.byref(pos), C.byref(body))
    assert (body.data, body.len, pos.value) == (C.addressof(data) + 2, 3, 5)
    assert packet(data, len(data), C.byref(pos), C.byref(empty))
    assert (empty.len, pos.value) == (0, 7)
    assert not packet(data, len(data), C.byref(pos), C.byref(body))
    assert pos.value == 7 and C.string_at(body.data, body.len) == b"A\0B"

    cells = (C.c_uint32 * 3)(12, 34, 56)
    trimmed = api.bind("vive_trim")(cells, len(cells), 1)
    assert trimmed.ok
    rest = trimmed.out_rest
    assert rest.len == 2 and rest.data == C.addressof(cells) + 4
    C.c_uint32.from_address(rest.data).value = 123
    assert list(cells) == [12, 123, 56]

    find = api.bind("vive_find")
    reason = Word(17)
    found = find(data, len(data), C.byref(reason), 2)
    assert found.ok and found.out_body.data == C.addressof(data) + 2
    refused = find(data, len(data), C.byref(reason), 11)
    assert refused.refused and refused.out_code == C.addressof(reason)

    inspect = api.bind("vive_inspect")
    accepted = inspect(255)
    assert accepted.ok and accepted.out_item.ready and not accepted.out_reason.ready
    rejected = inspect(256)
    assert rejected.refused and not rejected.out_item.ready and rejected.out_reason.ready
    count = Word()
    assert api.bind("vive_report")(C.byref(rejected.out_reason), C.byref(count))
    assert count.value == 256 and not rejected.out_reason.ready


def resize_owner(work):
    src = work / "palette"
    src.mkdir()
    (src / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="palette"\nversion="1"\n[dependencies]\nstd={modules=["owned_vector"]}\n[exports]\n'
        'create="vive_create"\nadd="vive_add"\nborrow="vive_borrow"\ncount="vive_count"\nretire="vive_retire"\n'
        'capture="vive_capture"\nsize="vive_size"\nmatch_size="vive_match_size"\n'
        '[native]\nsignatures="palette_api"\n')
    (src / "lib.vive").write_text(
        'pub import "palette.vive" (Colors, Palette, Palette as Board, Summary, Summary as Count, '
        'create, add, borrow, count, retire, capture, size, match_size)\n')
    # The owner size and field offset change. The native signatures stay the same.
    for i, extra in enumerate(["", "label:word "]):
        (src / "palette.vive").write_text(f"""import std.owned_vector (vector_push)
pub record Colors data:buffer<u32>
pub record Palette {extra}colors:Colors
pub opaque record Summary {extra}size:word derive copy forget
pub fn capture(p:&Palette) -> s:Summary
  s = Summary(..0)
  s.size = p.colors.data.len
pub fn size(s:Summary):word => s.size
pub fn match_size(take s:Summary, expected:word) ! s
  guard s.size == expected
  drop(s)
pub fn create() -> p:Palette => .(..0)
pub fn add(edit p:Palette, val color:u32)
  vector_push(edit p.colors.data, move color)
pub fn borrow(p:&Palette) -> c:&Colors@p => &p.colors
pub fn count(c:&Colors) -> n:word => c.data.len
pub fn retire(take p:Palette, expected:word) ! p
  if expected == 0
    fault()
  guard p.colors.data.len == expected
  drop(p)
""")
        product = work / f"palette{i}.so"
        vive.build(src, product, cc=CC, cache=work / "cache")
        api = Bindings(C.CDLL(str(product)), "palette_api")
        n = Word()
        with api.owner("Palette") as p, api.owner("Summary") as info:
            assert api.bind("vive_create")(p)
            assert api.bind("vive_add")(p, 0xabcdef)
            colors = Reader()
            assert api.bind("vive_borrow", release_gil=False)(p, C.byref(colors))
            assert api.bind("vive_count")(colors, C.byref(n)) and n.value == 1
            assert api.bind("vive_capture")(p, info) and info.live
            retire = api.bind("vive_retire")
            assert not retire(p, 2) and p.live
            assert not retire(p, 0) and not p.live
            assert api.bind("vive_size")(info, C.byref(n)) and n.value == 1
            assert not api.bind("vive_match_size")(info, 2) and info.live
            assert api.bind("vive_match_size")(info, 1) and not info.live
            assert api.bind("vive_create")(p)


def package_cleanup(work):
    # Stage with default visibility. Each library must call its own finish worker.
    events = []
    notify = C.CFUNCTYPE(None, Word)(events.append)
    for tag in (1, 2):
        src = work / f"ticket{tag}"
        src.mkdir()
        (src / "vive.toml").write_text(
            f'[package]\nlanguage="1"\nname="{src.name}"\nversion="1"\n[exports]\nrun="vive_ticket"\n'
            f'[native]\ntrust=["{src.name}@1/lib.vive"]\n')
        (src / "lib.vive").write_text(f"""places: word
opaque record Ticket dispose via finish callback:word
extern c noescape fn notify callback tag = *callback(_) void
fn finish callback
  notify(callback {tag})
pub fn run callback
  using ticket := Ticket(callback)
""")
        product = src / "ticket.so"
        out = src / "generated"
        units = vive.export_package(src, out, cache=work / "cache")["units"]
        subprocess.run([CC, "-shared", "-fPIC", "-I", vive.runtime,
                        *(out / unit for unit in units), "-o", product], check=True)
        lib = C.CDLL(str(product), mode=C.RTLD_GLOBAL)
        lib.vive_ticket.restype = C.c_bool
        assert lib.vive_ticket(Word(C.cast(notify, C.c_void_p).value))
    assert events == [1, 2]


def stage_native(work, package, trial, src):
    bundle = work / "staged"
    stage_env = dict(os.environ, CC="/missing", XDG_CACHE_HOME=str(work))

    def stage(name, source, *args):
        subprocess.run([sys.executable, "-I", "-m", "vive.stage", source, bundle / name,
                        *args, "--depfile", work / (name + ".d")], check=True, env=stage_env)

    # A different wheel's metadata can appear earlier on Python's search path.
    other = work / "other/vive_compiler-0.dist-info"
    other.mkdir(parents=True)
    (other / "METADATA").write_text("Name: vive-compiler\nVersion: 0\n")
    reported = subprocess.check_output([sys.executable, "-m", "vive", "--version"], cwd=other.parent, text=True)
    assert reported.strip() == version("vive-compiler")
    subprocess.run([sys.executable, "-m", "vive.stage", src, bundle / "map", "run=vive_index",
                    "--depfile", work / "map.d"], cwd=other.parent, check=True, env=stage_env)
    assert "std/map.vive" in (work / "map.d").read_text()
    stage("objects", FIXTURES / "object_views/access.vive", "nested_edit=vive_edit")
    rows = work / "rows.vive"
    rounded = work / "rounded.vive"
    rounded.write_text("pub import std.bfloat16 (narrow_row)\n")
    override = work / "rounding.vive"
    override.symlink_to(rounded)
    rows.write_text("""import "rounding.vive" (narrow_row)
pub fn convert(dst:mutbytes, src:bytes)
  narrow_row(dst, src)
""")
    stage("rows", rows, "convert=vive_convert")
    ieee = FIXTURES.parents[1] / "bench/ieee"
    stage("ieee", ieee / "binary_rows.vive",
          *(f"row_{op}=vive_row_{op}" for op in ("add", "sub", "mul", "div", "chain", "ratio")))
    shutil.copyfile(ieee / "binary_rows.c", bundle / "binary_rows.c")
    report = json.loads(subprocess.check_output(
        [sys.executable, "-I", "-m", "vive", "loops", rows, "convert", "--json"]))
    assert any(offer["disposition"] == "selected"
               for profile in report["profiles"] for offer in profile["plan"]["offers"])
    stage("packet", package)
    stage("data", FIXTURES / "packages/data")
    assert "policy.vive" in (work / "packet.d").read_text()

    def timestamps():
        return {p.name: p.stat().st_mtime_ns for p in (bundle / "packet").glob("*.c")}

    initial = timestamps()
    (bundle / "linked.cc").write_text("""#include "package-decls.h"
bool linked(uint8_t *input, uint64_t *result) {
    return vive_packet_accept(input, 4, 0, result);
}
""")
    (bundle / "main.cc").write_text("""#include "vive_index.abi.h"
#include "inline/client.h"
#include "package.h"
#include "data/package.h"
bool linked(uint8_t *, uint64_t *);
#include "vive_convert.abi.h"
#include "vive_edit.abi.h"
extern "C" void binary_rows(void);
int main(int argc, char**) {
    binary_rows();
    uint64_t result;
    if (!vive_lookup(7, &result) || result != 15 || result != levels[7]) return 4;
    uint8_t input[4] = {};
    const bool edited = argc > 1;
    if (!linked(input, &result) || result != edited) return 1;
    namespace v = vive::borrowed;
    if (v::get_if<v::vive_packet_accept>(input, 0) != edited) return 1;
    uint8_t row[4 * 33] = {0, 128, 129, 63}, out[2 * 33];
    const int first = argc > 2 ? 129 : 130;
    if (!vive_convert(out, sizeof out, row, sizeof row) || out[0] != first || out[1] != 63) return 2;
    alignas(uint64_t) uint8_t records[32] = {0, 171};
    if (!vive_edit(records, sizeof records, 0, 1, &result) || result != 19 || records[1] != 171) return 3;
    return !(vive_index(91, &result) && result == 91);
}
""")
    (bundle / "CMakeLists.txt").write_text("""cmake_minimum_required(VERSION 3.19)
project(consumer LANGUAGES C CXX)
add_executable(consumer main.cc linked.cc binary_rows.c)
target_compile_definitions(consumer PRIVATE "$<$<COMPILE_LANGUAGE:CXX>:VIVE_CPP_SPANS>")
target_precompile_headers(consumer PRIVATE
  "$<$<COMPILE_LANGUAGE:CXX>:${CMAKE_CURRENT_SOURCE_DIR}/packet/package-decls.h>")
target_compile_features(consumer PRIVATE c_std_11 cxx_std_20)
target_compile_options(consumer PRIVATE -fno-fast-math -ffp-contract=off)
if(VIVE_MODULE)
  include("${VIVE_MODULE}")
  vive_generate("../active.vive" "${CMAKE_CURRENT_SOURCE_DIR}/packet")
  vive_generate("../rows.vive" "${CMAKE_CURRENT_SOURCE_DIR}/rows" convert=vive_convert)
endif()
foreach(group packet map rows ieee objects data)
  include(${group}/sources.cmake)
  if(NOT VIVE_MODULE AND group STREQUAL "packet"
     AND CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR STREQUAL "x86_64")
    set_source_files_properties(${VIVE_SOURCES} PROPERTIES
      COMPILE_DEFINITIONS [=[VIVE_TARGET_CLONES="avx2"]=])
  endif()
  target_sources(consumer PRIVATE ${VIVE_SOURCES} ${VIVE_RUNTIME_SOURCES})
  target_include_directories(consumer PRIVATE ${VIVE_INCLUDE_DIRS})
  foreach(unit IN LISTS VIVE_SOURCES)
    get_source_file_property(package "${unit}" VIVE_PACKAGE)
    get_source_file_property(origin "${unit}" VIVE_ORIGIN)
    get_source_file_property(procedure "${unit}" VIVE_PROCEDURE)
    get_source_file_property(exports "${unit}" VIVE_EXPORTS)
    if("vive_packet_accept" IN_LIST exports)
      list(APPEND accept_units "${unit}")
    endif()
    if(package STREQUAL "packets@1" AND origin STREQUAL "policy.vive" AND procedure STREQUAL "packet.valid")
      list(APPEND policy_units "${unit}")
    endif()
  endforeach()
endforeach()
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/policy_units" "${policy_units}")
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/accept_units" "${accept_units}")
find_package(Threads REQUIRED)
target_link_libraries(consumer PRIVATE Threads::Threads m)
""")
    def configure(directory, *options):
        subprocess.run(["cmake", "-S", bundle, "-B", directory, "-DCMAKE_BUILD_TYPE=Release",
                        "-DCMAKE_C_COMPILER=" + CC, *options], check=True, env=env)

    def run(directory, *args):
        subprocess.run(["cmake", "--build", directory, "--parallel"], check=True, env=env)
        subprocess.run([directory / "consumer", *args], check=True)

    env = dict(os.environ, XDG_CACHE_HOME=str(work))
    active = work / "active.vive"
    active.symlink_to(package)
    build = work / "build"
    configure(build, "-G", "Ninja", f"-DVIVE_MODULE={vive.cmake}", f"-DPython3_EXECUTABLE={sys.executable}")
    run(build)
    assert timestamps() == initial
    linked = next(build.rglob("linked.cc.o"))
    original = linked.stat().st_mtime_ns
    policy = package / "policy.vive"
    policy.write_text(policy.read_text().replace("value != 0", "value == 0"))
    run(build, "edited")
    assert linked.stat().st_mtime_ns == original
    updated = timestamps()
    assert updated.keys() == initial.keys()
    changed, = (k for k in initial if updated[k] != initial[k])
    assert Path((build / "policy_units").read_text()) == bundle / "packet" / changed
    assert "vive_packet_accept(" in Path((build / "accept_units").read_text()).read_text()

    # Retarget the explicit import through a directory link to an older file.
    branch = work / "variants/branch"
    branch.mkdir(parents=True)
    (override.parent / "branch").symlink_to(branch)
    override.unlink()
    override.symlink_to("branch/../selected.vive")
    selected = branch.parent / "selected.vive"
    truncate = work / "truncate.vive"
    upward = work / "upward.vive"
    upward.write_text("pub fn narrow_row(dst:mutbytes, src:bytes)\n"
                      "  dst[0] = src[2] + 1\n  dst[1] = src[3]\n")
    selected.symlink_to(upward)
    run(build, "edited")
    truncate.write_text(upward.read_text().replace(" + 1", ""))
    selected.unlink()
    selected.symlink_to(truncate)
    run(build, "edited", "truncate")
    selected.unlink()
    selected.symlink_to(upward)
    run(build, "edited")
    override.unlink()
    override.symlink_to(rounded)
    run(build, "edited")

    # Both manifests are older than the build. Only the project link changes.
    active.unlink()
    active.symlink_to(trial)
    run(build)
    active.unlink()
    active.symlink_to(package)
    run(build, "edited")

    bundle = bundle.rename(work / "native sources")
    configure(work / "offline")
    assert Path((work / "offline/policy_units").read_text()) == bundle / "packet" / changed
    run(work / "offline", "edited")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve())
