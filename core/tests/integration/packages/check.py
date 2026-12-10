"""Build actual consumer libraries across source and binary package boundaries."""
import ctypes
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile
import zlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def named_products(work):
    """The declaring package owns each C spelling, including inside a positional product."""
    provider, client = work/"planes", work/"shelf"
    provider.mkdir()
    client.mkdir()
    manifest = '[package]\nname="planes"\nversion="1"\n[exports]\ndimensions="vive_dimensions"\n'
    (provider/"lib.vive").write_text("""defaults word wrapping
struct Plane width:u8 signed field_signed f0 UINT64_MAX
struct Palette rows:Plane[2]
struct Scale kind:u8 factor:f32
codes Plane c = Tall=13 Wide
codes Width c = Largest=0xffffffffffffffff
codes Axis c = Right Left
codes Access c = public
fn dimensions seed -> :Palette
  tabulate 16
  plane := Plane(u8(seed), 7, 3, 11, 99)
  let rows:Plane[2]
  array.fill rows plane
  return Palette(rows)
""")
    (client/"lib.vive").write_text("""defaults word wrapping
struct Shelf palette:Palette scale:Scale stamp:f64
fn shelf seed -> :Shelf
  return Shelf(dimensions(seed)?, Scale(3, 1.0), 0.0)
fn labels shelf:Shelf -> sum
  plane := shelf.palette.rows[1]
  return word(plane.width) + plane.signed + plane.field_signed + plane.f0
fn install(edit data:mutbytes, seed)
  let output:mutview<Palette>
  view.open output data 0 1 ?
  palette := dimensions(seed)?
  view.write output 0 palette ?
""")
    config = '[package]\nname="shelf"\nversion="1"\n[exports]\nshelf="vive_shelf"\nlabels="vive_labels"\ninstall="vive_install"\n'
    cache, lib = work/"shelf-cache", work/"shelf.a"
    provider_args = ("--kind", "static", "--header", work/"plane.h", "-o", work/"plane.a")
    (provider/"vive.toml").write_text(manifest)
    invoke(provider, cache, "build", *provider_args)
    (provider/"vive.toml").write_text(manifest+'[native]\nmembers="source"\n')
    invoke(provider, cache, "build", *provider_args)
    invoke(provider, cache, "pack", "-o", work/"planes.vpkg")
    for dep in ('path="../planes"', 'artifact="../planes.vpkg"'):
        (client/"vive.toml").write_text(config+'[dependencies]\nplanes={'+dep+'}\n')
        invoke(client, cache, "build", "--kind", "static", "--header", work/"shelf.h", "-o", lib)
        for cc, ext, standard, headers in (("cc","c","c11",("plane","shelf")), ("c++","cc","c++17",("shelf","plane")),
                                           ("c++","cc","c++20",("plane","shelf"))):
            src = work/f"read.{ext}"
            src.write_text('#define VIVE_CPP_SPANS\n#define VIVE_CPP_NAMES\n#define Left 1\n' +
                           "".join(f'#include "{h}.h"\n' for h in headers) + """#include <string.h>
#ifdef __cplusplus
#include <type_traits>
using Plane = vive::codes::Plane;
static_assert(std::is_same_v<std::underlying_type_t<Plane>, int> && int(Plane::Wide) == 14);
static_assert(uint64_t(vive::codes::Width::Largest) == UINT64_MAX);
static_assert(std::is_same_v<vive::types::Plane, vv_obj_Plane>);
#if __cplusplus >= 202002L
static_assert(&vive::functions::shelf::shelf == &vive::borrowed::vive_shelf);
#endif
namespace vive::codes { enum class Axis {}; enum class Access {}; }
#endif
int main(void) {
  vv_obj_Shelf shelf;
  if (!vive_shelf(13, &shelf)) return 1;
  memset(&shelf.f0, 0xAB, sizeof(shelf.f0));
  if (!vive_install((uint8_t *)&shelf.f0, sizeof(shelf.f0), 13)) return 2;
  for (size_t i = 0; i < 2; ++i) {
    vv_obj_Plane *item = &shelf.f0.rows.data[i];
    for (size_t j = sizeof(item->width); j < offsetof(vv_obj_Plane, field_signed); ++j)
      if (((unsigned char *)item)[j] != 0xAB) return 3;
  }
  vv_obj_Plane *p = &shelf.f0.rows.data[1];
  if (p->width != 13 || p->field_signed != 7 || p->field_field_signed != 3 ||
      p->field_f0 != 11 || p->field_UINT64_MAX != 99) return 4;
#if defined(__cplusplus) && __cplusplus >= 202002L
  namespace v = vive::borrowed;
  shelf.f1.factor = 0x7f800123;
  static_assert(!std::is_invocable_v<decltype(v::values), vv_obj_Palette>);
  auto scale = v::values(shelf.f1);
  static_assert(std::is_same_v<decltype(scale.factor), float>);
  if (std::bit_cast<uint32_t>(scale.factor) != shelf.f1.factor || v::bits(scale).kind != 3) return 5;
  auto saved = v::bits<vv_obj_Shelf>({shelf.f0, shelf.f1, -0.0});
  auto [palette, raw, stamp] = v::values(saved);
  if (raw.factor != shelf.f1.factor || std::bit_cast<uint64_t>(stamp) != (uint64_t{1} << 63)) return 6;
#endif
  p->field_field_signed = 17;
  uint64_t sum;
  return !vive_labels(shelf, &sum) || sum != 48;
}
""")
            subprocess.run([cc, "-std="+standard, "-I", ROOT/"core/runtime", src, lib, "-o", work/"read"], check=True)
            subprocess.run([work/"read"], check=True)


def worker_recovery(work):
    request = work / "wire.json"
    output = work / "wire.admitted"
    request.write_text(json.dumps(dict(identity="wire@1", directory=str(HERE/"wire"), sources=["lib.vive"],
                                       providers=[], imports=[], previous=None)))
    commands = [["admit", str(work/"missing.json"), str(output)], ["admit", str(request), str(output)]]
    replies = subprocess.check_output([ROOT/"core/.lake/build/bin/packageCore", "serve"],
        input="".join(json.dumps(cmd)+"\n" for cmd in commands), text=True)
    error, success = map(json.loads, replies.splitlines())
    assert "missing.json" in error and success is None
    assert "wire_read" in json.loads(output.read_text())["checked"]


def published_scalar_expression(work):
    """Open a scalar native expression emitted before grouped results existed."""
    tool = ROOT / "core/.lake/build/bin/packageCore"
    request, result = work / "scalar-request.json", work / "scalar-result.json"
    module = HERE.parent / "ambient_f32"
    request.write_text(json.dumps(dict(identity="numeric@1", directory=str(module),
                                       sources=["policy.vive"], providers=[], imports=[])))
    subprocess.run([tool, "admit", request, result], check=True)
    image = json.loads(result.read_text())["image"]
    member = next(m for m in image["members"] if m["signature"]["name"].startswith("abs_sum@"))
    previous = json.loads((HERE / "native-scalar-leaf.json").read_text())
    member["signature"]["nativeLeaf"] = member["body"]["decl"]["nativeLeaf"] = previous
    unit = work / "scalar-unit.json"
    unit.write_text(json.dumps(image))
    request.write_text(json.dumps([str(unit)]))
    subprocess.run([tool, "declarations", request, result], check=True)


def invoke(manifest, cache, action="build", *options, success=True):
    proc = subprocess.run([ROOT/"vive", "package", action, manifest, "--cache", cache, *options],
                          capture_output=True, text=True)
    if success:
        if proc.returncode:
            raise RuntimeError(proc.stderr)
        return json.loads(proc.stdout) if action != "lock" else proc.stdout
    assert proc.returncode and proc.stderr
    return proc.stderr


def c_entries(work):
    from concurrent.futures import ThreadPoolExecutor

    project = work / "entries"
    project.mkdir()
    (project / "lib.vive").write_text("""places: word
fn advance pc base step -> :word
  if !pc || !step then fail
  base + step
fn echo(x:i32) -> :i32 = x
pub extern c threadsafe noescape thread_swap next -> previous = cursor thread_local
pub extern c threadsafe noescape global_swap next -> previous = cursor global
fn remember x limit
  if x >= limit then return
  old = thread_swap(x)?
""")
    source = project / "vive.toml"
    spec = """[package]
name="entries"
version="1"
[exports]
advance="vive_checked_advance"
echo="vive_checked_echo"
thread_swap="vive_thread_swap"
global_swap="vive_global_swap"
remember="vive_remember"
[native]
trust=["entries@1/lib.vive"]
[native.c_abi]
swap_here="vive_thread_swap(uint64_t) -> uint64_t"
swap_image="vive_global_swap(uint64_t) -> uint64_t"
offset="vive_checked_advance(caller, void*, size_t) -> void*"
relay="vive_checked_echo(int) -> int"
"""
    source.write_text(spec)
    client = project / "main.c"
    client.write_text("""#include "client.h"
int main(void) {
  char data[4];
  if (!vive_remember(7, 7) || swap_here(0)) return 1;
  if (!vive_remember(7, 8) || swap_here(0) != 7) return 1;
  return offset(data, 2) != data + 2 || offset(data, 0) || relay(-8) != -8;
}
""")
    cache = project / "cache"
    lib, exe = project / "client.a", project / "client"
    options = ("--kind", "static", "--header", project / "client.h", "-o", lib)
    invoke(project, cache, "build", *options)
    subprocess.run(["cc", client, lib, "-o", exe], check=True)
    subprocess.run([exe], check=True)
    source.write_text(spec.replace("relay=", "renamed="))
    lib = project / "client.so"
    invoke(project, cache, "build", "--kind", "shared", "-o", lib)
    # Two global libraries must still dispatch to their own checked workers.
    # Changing only the guard must change the cached entry's empty path.
    code = project / "lib.vive"
    code.write_text(code.read_text().replace("x >= limit", "x > limit"))
    other = project / "other.so"
    invoke(project, cache, "build", "--kind", "shared", "-o", other)
    loaded, twin = [ctypes.CDLL(str(f), mode=ctypes.RTLD_GLOBAL) for f in (lib, other)]
    for image in (loaded, twin):
        for fn in (image.swap_here, image.swap_image):
            fn.argtypes, fn.restype = [ctypes.c_uint64], ctypes.c_uint64
        image.vive_remember.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
        image.vive_remember.restype = ctypes.c_bool
    assert loaded.swap_image(47) == twin.swap_image(81) == 0
    assert loaded.vive_remember(7, 7) and loaded.swap_here(6) == 0
    assert twin.vive_remember(7, 7) and twin.swap_here(0) == 7
    with ThreadPoolExecutor() as threads:
        assert threads.submit(loaded.swap_image, 19).result() == 47
        assert threads.submit(loaded.swap_here, 8).result() == 0
    assert loaded.swap_here(0) == 6 and twin.swap_image(0) == 81
    assert loaded.renamed(-9) == -9 and not hasattr(loaded, "relay")
    source.write_text(spec.replace("void*, size_t", "void*, unsigned"))
    assert "vive_checked_advance" in invoke(project, cache, "build", *options, success=False)
    source.write_text(spec)
    code.write_text(code.read_text().replace("global_swap next", "global_swap(edit next:word)"))
    assert "one word by value" in invoke(project, cache, "interface", success=False)


def native_services(work):
    source = HERE / "native_services"
    assert not invoke(source, work / "cache", "interface")["requires_default_fp"]
    assert not invoke(source, work / "cache", "inspect", "--entry", "run_fp")["default_fp_path"]
    lib = work / "host.a"
    exe = work / "host"
    invoke(source, work / "cache", "build", "--profile", "release", "--kind", "static",
           "--header", work / "native_services.h", "-o", lib)
    subprocess.run(["cc", "-std=c11", "-I", work, "-I", ROOT / "core/runtime",
                    source / "client.c", lib, "-lm", "-pthread", "-o", exe], check=True)
    subprocess.run([exe], cwd=work, check=True)


def ambient_calls(work):
    project = work / "rounding-project"
    shutil.copytree(HERE / "ambient", project)
    api = invoke(project, work / "cache", "interface")
    assert api["requires_default_fp"] == ["double_sum"]
    path = invoke(project, work / "cache", "inspect", "--entry", "double_sum")["default_fp_path"]
    assert [s["procedure"] for s in path] == ["double_sum", "twice"]
    assert path[-1]["operation"].startswith("fp.add ") and "client.vive" in path[-1]["location"]
    lib = work / "rounding.so"
    exe = work / "rounding"
    plan = invoke(project, work / "cache", "build", "--profile", "release",
                  "--header", work / "rounding.h", "-o", lib)
    assert plan["imported_bodies"]["vive_samples"]
    signed, = plan["imported_bodies"]["vive_convert_samples"]
    assert signed.endswith("i32")
    subprocess.run(["cc", "-I", work, HERE / "ambient/client.c", lib, "-lm", "-o", exe], check=True)
    subprocess.run([exe], check=True)

    # Changing only the defining policy should re-elaborate the imported family.
    family = project / "formulas.vive"
    family.write_text(family.read_text().replace("wrapping ambient", "wrapping"))
    api = invoke(project, work / "cache", "interface")
    assert api["requires_default_fp"] == ["double_sum", "family_sum"]


def linked_fp_controls(work):
    """Two entries share an integer helper with successive foreign calls."""
    provider, app = work/"notes", work/"control-test"
    provider.mkdir()
    app.mkdir()
    helper = """interface Notes
  fn note(self:ref<Self>, step:word)
dynamic Observer = Notes
fn deliver(io:ref<Observer>, step:word, initial:word=0)
  io.note(initial)?
  io.note(step)?
"""
    caller = """fn strict_sum(io:ref<Observer>, step:word, a b:f64) -> sum:f64
  deliver(io, step)?
  return a + b

fn report(io:ref<Observer>, step:word)
  deliver(..)?
"""
    (provider/"lib.vive").write_text(helper)
    (provider/"vive.toml").write_text('[package]\nname="notes"\nversion="1"\n'
                                      '[native]\ntrust=["notes@1/lib.vive"]\n')
    cache = work/"controls-cache"
    invoke(provider, cache, "pack", "--profile", "release", "-o", work/"notes.vpkg")
    exports = '[package]\nname="client"\nversion="1"\n[exports]\nstrict_sum="vive_strict_sum"\nreport="vive_report"\n'
    for mode in ("local", "separate", "archive"):
        if mode == "archive":
            config = '[dependencies]\nnotes={artifact="../notes.vpkg"}\n[native]\ntrust=["notes@1/lib.vive"]\n'
            (app/"lib.vive").write_text(caller)
        else:
            config = '[native]\ntrust=["client@1/lib.vive"]\nlocal=["vive_strict_sum","vive_report"]\n'
            if mode == "separate":
                config += 'separate=["lib.vive#deliver"]\n'
            (app/"lib.vive").write_text(helper + caller)
        (app/"vive.toml").write_text(exports + config)
        lib, exe = work/f"{mode}.a", work/f"controls-{mode}"
        if mode == "separate":
            # The integer worker is cached before any caller needs its protected entry.
            (app/"lib.vive").write_text(helper + caller.replace("return a + b", "return a"))
            invoke(app, cache, "build", "--kind", "static", "-o", lib)
            (app/"lib.vive").write_text(helper + caller)
        invoke(app, cache, "build", "--profile", "release", "--kind", "static",
               "--header", work/"controls.h", "-o", lib)
        subprocess.run(["cc", "-I", work, HERE/"linked-controls.c", lib, "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


def table_domain(work):
    """An edited lookup can begin succeeding beyond the precomputed prefix."""
    project = work / "palette"
    project.mkdir()
    (project / "vive.toml").write_text("""[package]
name = "palette"
version = "1"
sources = ["levels.vive", "colors.vive"]
[[exports]]
prefix = "vive_"
procedures = ["Queries::*", "tint"]
inline = true
""")
    (project / "colors.vive").write_text("""imports levels
defaults word wrapping
codes Queries = shade alternate
struct Swatch bits:word[2] value:u8
fn palette_row i -> :Swatch
  tabulate 2
  let bits:word[2] = ..0
  bits[i >> 6] = 1 << (i & 63)
  value = Level_value[i]
  .(..)?
fn shade i -> :Swatch
  return palette_row(i)?
fn alternate i:u8 -> :Swatch
  tabulate 256
  return palette_row(word(i) & 1)?
fn tint i -> :u8
  tabulate 2
  guard i < Level.len
  u8(3 + 2*i)
""")
    client = work / "colors.cc"
    client.write_text("""#include "palette.h"
int main(int argc, char**) {
  uint64_t ordinals[] = {0, 1, 2, 3, 127, 128, UINT64_MAX};
  for (auto i : ordinals) {
    const bool live = i < 2 || (i == 2 && argc > 1);
    const uint64_t want = live ? 3 + 2*i : 99;
    vv_obj_Swatch row{};
    row.field_value = 99;
    if (vive_shade(i, &row) != live || row.field_value != want) return 1;
    if ((vive_shade)(i, &row) != live || row.field_value != want) return 2;
    uint8_t tint = 99;
    if (vive_tint(i, &tint) != live || tint != want) return 4;
    if ((vive_tint)(i, &tint) != live || tint != want) return 5;
  }
  for (unsigned i=0; i<256; ++i) {
    vv_obj_Swatch row{};
    if (!vive_alternate(i, &row) || row.field_value != 3 + 2*(i & 1)) return 3;
  }
}
""")
    cache, library, exe = work/"data-cache", work/"palette.so", work/"read-palette"
    for extra in (False, True, False):
        levels = "codes Level columns value:u8\n  Dark 3\n  Light 5\n"
        (project/"levels.vive").write_text(levels + ("  White 7\n" if extra else ""))
        invoke(project, cache, "build", "--kind", "shared", "--profile", "release",
               "--header", work/"palette.h", "-o", library)
        subprocess.run([shutil.which("clang++") or "c++", "-Werror", "-O2", "-std=c++20", "-I", ROOT/"core"/"runtime",
                        client, library, "-o", exe], check=True)
        subprocess.run([exe, *(["white"] if extra else [])], check=True)


def lane_tables(work):
    project = work / "ranges"
    project.mkdir()
    (project / "vive.toml").write_text("""[package]
name = "ranges"
version = "1"
sources = ["lookup.vive"]
[exports]
convert = "vive_convert"
""")
    # Shrinking the domain makes ordinal 33 succeed through the ordinary
    # provider, followed by refusal at 34 after exactly 31 final stores.
    for step, extent in enumerate((37, 33, 37)):
        (project / "lookup.vive").write_text(f"""defaults word wrapping
private coefficient key -> :u8
  tabulate {extent}
  if key == {extent + 1} fail
  return u8(240 / (key + 1))

private bias edit key
  tabulate u8 32
  guard key < 32
  key = (key ^ 7) & 15

fn convert edit dst:mutbytes src:bytes
  for i in ..dst.len
    n = src[i]
    static for shift in [0 1 2]
      y = word(coefficient((n & 31) + 3)?)
      n = (y + shift) & 31
      bias(edit n)?
    dst[i] = n
""")
        lib = work / f"ranges-{step}.so"
        invoke(project, work / "cache", "build", "--profile", "release", "--kind", "shared", "-o", lib)
        convert = ctypes.CDLL(str(lib)).vive_convert
        convert.argtypes = [ctypes.c_void_p, ctypes.c_size_t] * 2
        convert.restype = ctypes.c_bool
        source = bytes(range(64))
        initial = bytes([171]) * len(source)
        dst = ctypes.create_string_buffer(initial, len(source))
        assert convert(dst, len(source), source, len(source)) == (extent == 37)
        written = len(source) if extent == 37 else 31
        expected = bytearray(initial)
        for i, n in enumerate(source[:written]):
            for shift in range(3):
                n = ((240 // ((n & 31) + 4) + shift) ^ 7) & 15
            expected[i] = n
        assert dst.raw == expected


def typed_tables(work):
    project = work / "tiles"
    project.mkdir()
    (project / "vive.toml").write_text("""[package]
name = "tiles"
version = "1"
sources = ["geometry.vive", "regions.vive"]
[exports]
region = "vive_region"
edge_pair = "vive_edge_pair"
[native]
separate = ["geometry.vive#origin"]
""")
    (project / "regions.vive").write_text("""imports geometry
defaults word wrapping
struct Region point:Point edges:u8[2] first:i64

private fn edge_row(index:word): u8[2]
  tabulate 8
  guard index < 8
  let edges:u8[2] = ..0
  edges[0] = u8(index & 7)
  edges[1] = u8(index & 3)
  return edges

fn region index:i32 -> :Region
  tabulate Tile.len
  if index == 5 fail
  return Region(origin(index)?, edge_row(index.bits & 7)?, i64.min)

fn edge_pair left right column:word -> :u8
  a := edge_row(left)?
  b := edge_row(right)?
  b[column] += 8
  return a[column] + b[column]
""")
    class Point(ctypes.Structure):
        _fields_ = [("x", ctypes.c_int16), ("y", ctypes.c_int16)]

    class Region(ctypes.Structure):
        _fields_ = [("point", Point), ("edges", ctypes.c_uint8 * 2), ("first", ctypes.c_int64)]

    geometry = project / "geometry.vive"
    for shift in (8, 4):
        geometry.write_text(f"""defaults word wrapping
codes Tile = Center Left Right Top Bottom
struct Point x y:i16

fn origin index:i32 -> :Point
  return Point(i16(index) - {shift}, i16(index) + 2)
""")
        lib = work / f"tile{shift}.so"
        built = invoke(project, work/"cache", "build", "--kind", "shared", "-o", lib)
        assert not built["imported_bodies"]["vive_region"], built
        read = ctypes.CDLL(str(lib)).vive_region
        read.argtypes, read.restype = [ctypes.c_int32,ctypes.POINTER(Region)], ctypes.c_bool
        for i in range(-1,9):
            row = Region()
            assert read(i, ctypes.byref(row)) == (i != 5)
            if i != 5:
                assert (row.point.x,row.point.y) == (i-shift,i+2)
                assert list(row.edges) == [i & 7,i & 3] and row.first == -(1 << 63)
    # One consumer reads the selected row while the other edits its own copy.
    pair = ctypes.CDLL(str(lib)).vive_edge_pair
    pair.argtypes = [ctypes.c_uint64] * 3 + [ctypes.POINTER(ctypes.c_uint8)]
    pair.restype = ctypes.c_bool
    for key in range(9):
        for column in range(3):
            value = ctypes.c_uint8(255)
            ok = pair(key, key, column, ctypes.byref(value))
            assert ok == (key < 8 and column < 2)
            assert value.value == (8 + 2 * (key & (7 >> column)) if ok else 255)
    # Evaluate through the archive even though the helper has its own native object.
    invoke(project, work/"cache", "pack", "-o", work/"tiles.vpkg")
    client = work / "tile_client"
    client.mkdir()
    (client / "vive.toml").write_text("""[package]
name = "tile_client"
version = "1"
[dependencies]
tiles = {artifact = "../tiles.vpkg"}
[exports]
extract = "vive_extract"
""")
    for field, expected in (("x", -3), ("y", 3)):
        (client / "lib.vive").write_text(f"""fn extract(index:i32) -> x:i16
  tabulate 4
  tile := region(index)?
  return tile.point.{field}
""")
        dll = work / f"tile_{field}.so"
        invoke(client, work/"cache", "build", "--kind", "shared", "-o", dll)
        extract = ctypes.CDLL(str(dll)).vive_extract
        extract.argtypes, extract.restype = [ctypes.c_int32, ctypes.POINTER(ctypes.c_int16)], ctypes.c_bool
        x = ctypes.c_int16()
        assert extract(1, ctypes.byref(x)) and x.value == expected
        assert not extract(5, ctypes.byref(x)) and x.value == expected
    # One more ordinal moves the refusal from ordinary execution into the initializer.
    geometry.write_text(geometry.read_text().replace("Top Bottom", "Top Bottom Corner"))
    error = invoke(project, work/"cache", "build", "--kind", "shared", "-o", lib, success=False)
    assert "'region'[5]: initializer refused" in error, error


def prepared_worker_calls(work):
    """Repeated calls with overlapping reads, fresh windows and a reentrant host."""
    app, cache = work / "visits", work / "visits-cache"
    app.mkdir()
    (app / "vive.toml").write_text('''[package]
name = "visits"
version = "1"
[exports]
walk = "vive_walk"
again = "vive_again"
first = "vive_first"
[native]
trust = ["visits@1/lib.vive"]
local = ["vive_walk","vive_again","vive_first"]
separate = ["lib.vive#sample"]
''')
    source = '''extern c notify(fp:word, index:word) = *fp(_) void
struct Counter n:word step:word=1

private fn sample(edit state mask shift offset:Counter, buffer selected:bytes, index step bias scale factor:word)
  x := word(buffer[index])
  guard x & 1
  state.n = ((x + bias) * scale + word(selected[0]) * factor) ^ ((mask.n << shift.n) + offset.n)
  mask.n ^= x
  shift.n += shift.step
  offset.n += step * offset.step
  return

private fn observe(edit state mask shift offset:Counter, buffer selected:bytes, index step bias scale factor:word) -> value:word
  state.n = 777
  sample(..)?
  return state.n

fn walk(callback:word, data:bytes, count bias scale factor m s o:word) -> total:word
  sum := 0
  state mask shift offset := Counter(0), Counter(m), Counter(s), Counter(o)
  start := bias + word(data[0])
  for i in 0..count
    if callback
      notify(callback, i)?
    if try observe(edit state mask shift offset, data, data[i,1], i, i+1, start, scale, factor, value)
      sum = sum + value
      drop value
    else
      sum = sum + 1
  return sum

fn first(data:bytes) -> value:word
  state mask shift offset := Counter(0), Counter(4), Counter(5), Counter(6)
  return observe(edit state mask shift offset, data, data, 0, 1, 1 + word(data[0]), 2, 3)?
'''
    variant = source.replace("scale, factor,", "scale + i, factor + i,")
    again = "fn again(" + variant.split("fn walk(", 1)[1].split("fn first(", 1)[0]
    again = again.replace("return sum", "return sum + 1")
    word = ctypes.c_uint64
    seq, child = bytes([19, 2, 17, 6, 3]), bytes([5, 31, 7])
    outer, inner = (3, 4, 5, 6, 1, 7), (11, 2, 9, 2, 4, 5)
    # Each activation samples a separate start before it can call back.
    # Making two more inputs invariant also changes the unedited caller.
    for indexed, body in [(1, variant), (0, source)]:
        (app / "lib.vive").write_text(body + "\n" + again)
        path = work / f"visits-{indexed}.so"
        stats = invoke(app, cache, "build", "--profile", "release", "--kind", "shared", "-o", path)
        if not indexed:
            assert "vive_again" in stats["objects"] and "vive_first" not in stats["objects"]
        lib = ctypes.CDLL(str(path))
        walk = lib.vive_walk
        walk.argtypes = [word, ctypes.c_char_p, ctypes.c_size_t, *([word]*7), ctypes.POINTER(word)]
        walk.restype = ctypes.c_bool
        nested = []

        def expected(data, bias, scale, factor, mask, shift, offset, dynamic=indexed):
            total = 0
            for i, x in enumerate(data):
                if not x & 1:
                    total += 1
                    continue
                step = dynamic * i
                weight = (x + bias + data[0]) * (scale + step) + x * (factor + step)
                total += weight ^ ((mask << shift) + offset)
                mask, shift, offset = mask ^ x, shift + 1, offset + i + 1
            return total

        @ctypes.CFUNCTYPE(None, word)
        def reenter(i):
            if i == 2:
                value = word()
                ok = walk(0, child, len(child), len(child), *inner, ctypes.byref(value))
                nested.append((ok, value.value))

        callback = ctypes.cast(reenter, ctypes.c_void_p).value
        value = word()
        assert not walk(callback, seq, 0, len(seq), *outer, ctypes.byref(value))
        assert walk(callback, seq, len(seq), len(seq)+1, *outer, ctypes.byref(value))
        assert value.value == expected(seq, *outer) + 1
        assert nested == [(True, expected(child, *inner))]
        other = lib.vive_again
        other.argtypes, other.restype = walk.argtypes, walk.restype
        assert other(0, seq, len(seq), len(seq), *outer, ctypes.byref(value))
        assert value.value == expected(seq, *outer, dynamic=True) + 1
        first = lib.vive_first
        first.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(word)]
        first.restype = ctypes.c_bool
        assert first(seq, len(seq), ctypes.byref(value))
        assert value.value == expected(seq[:1], 1, 2, 3, 4, 5, 6)


def masked_calls(work):
    """A nested foreign call needs protection even when both frames are reused."""
    app = work / "masked"
    app.mkdir()
    (app / "vive.toml").write_text("""[package]
name = "masked"
version = "1"
[exports]
walk = "vive_walk"
length = "vive_length"
[native]
trust = ["masked@1/lib.vive"]
local = ["vive_walk"]
separate = ["lib.vive#sample"]
call_sites = ["vive_walk"]
[native.reborrow]
vive_walk = ["weights"]
""")
    (app / "lib.vive").write_text("""private fn read_weight(weights:bytes, index:word) -> n:word
  return word(weights[index])

extern c threadsafe noescape ambient visit(weights:bytes, index:word) -> n:word = visit_weight via read_weight(weights)

private fn sample(weights:bytes, index a b c d e scale:word) -> n:word
  x = visit(..)?
  y := f32.from_bits(scale)?
  z := y + y
  return x + a + b + c + d + e + z.bits

fn walk(edit dst:buffer<u8>, weights:bytes, count scale:word) -> total:word
  sum = dst.len
  for index in ..count
    x = sample(weights index count count count count count scale)?
    sum += x
  return sum

fn length(dst:ref<buffer<u8>>) -> size:word = dst.len
""")
    lib, exe = app / "calls.a", app / "calls"
    invoke(app, work / "cache", "build", "--profile", "release", "--kind", "static",
           "--header", app / "calls.h", "-o", lib)
    symbols = subprocess.check_output(["nm", lib])
    assert b"vv_exec_vive_walk" in symbols and b"vv_exec_args_" in symbols
    subprocess.run(["c++", "-std=c++20", "-O2", "-pthread", "-I", app, "-I", ROOT / "core/runtime",
                    HERE / "masked.cc", lib, "-lm", "-o", exe], check=True)
    subprocess.run([exe], check=True)


def readers(path, order, width):
    lib = ctypes.CDLL(str(path))
    for name in ("direct", "guarded"):
        fn = getattr(lib, f"vive_{name}_read")
        word = ctypes.c_uint64
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, word, ctypes.POINTER(word), ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        data = b"abcdefg"
        for index in (0, 1, 3, 4, 7, 2**64-1):
            a, b = word(13), word(17)
            result = fn(data, len(data), index, ctypes.byref(a), ctypes.byref(b))
            assert result == (index <= len(data)-4)
            expected = (int.from_bytes(data[index:index+4], order), width) if result else (13, 17)
            assert (a.value, b.value) == expected, (name, index, a.value, b.value, expected)


def suite(work):
    source, cache = work/"src", work/"cache"
    for name in ("wire", "direct", "guarded", "application"):
        shutil.copytree(HERE/name, source/name)
    app = source/"application"
    wire = source/"wire/lib.vive"
    original = wire.read_text()
    def build(stage, *opts):
        output = work / stage / "libreaders.so"
        return invoke(app, cache, "build", "-o", output, *opts), output

    cold, lib = build("cold", "--emit-dir", work/"c")
    readers(lib, "little", 4)
    assert len(cold["checked"]) == 5 and len(cold["objects"]) == 3, cold
    copy, = {s for names in cold["imported_bodies"].values() for s in names if "wire_5f_copy" in s}
    assert copy not in cold["objects"]
    assert set(invoke(app, cache, "loops")["units"]) == set(cold["objects"])
    sites = json.loads((work/"c/bounds.json").read_bytes())
    assert any(s["proved"] and "guarded" in s["procedure"] and "wire@1/lib.vive" in s["location"] for s in sites)
    assert any(not s["proved"] and "wire_5f_read" in s["procedure"] for s in sites)
    header = work / "readers.h"
    clean, shared = build("clean", "--header", header)
    archive = work / "libreaders.a"
    invoke(app, cache, "build", "--kind", "static", "-o", archive)
    client = work / "client.c"
    client.write_text("""#include "readers.h"
int main(void) {
    const uint8_t data[] = {1, 2, 3, 4};
    uint64_t n = 0, used = 0;
    return !vive_direct_read(data, sizeof(data), 0, &n, &used)
        || vive_guarded_read(data, sizeof(data), 1, &n, &used)
        || n != 0x04030201 || used != 4;
}
""")
    for library in (shared, archive):
        subprocess.run(["cc", "-std=c11", "-Werror=implicit-function-declaration", client, library,
                        f"-Wl,-rpath,{library.parent}", "-o", work/"readers"], check=True)
        subprocess.run([work/"readers"], check=True)
    assert not clean["plan_rebuilt"] and not clean["checked"] and not clean["linked"]
    wire.write_text(original.replace("add output a 1", "add output a 2"))
    private, _ = build("private")
    assert len(private["checked"]) == 1 and not private["plan_rebuilt"] and not private["objects"]
    wire.write_text(wire.read_text().replace("u32le", "u32be"))
    order, lib = build("order")
    assert set(order["checked"]) == {"wire_read"} and len(order["objects"]) == 3, order
    readers(lib, "big", 4)
    wire.write_text(wire.read_text().replace("set consumed 4", "set consumed 8"))
    generic, lib = build("generic")
    importers = {unit for unit, bodies in cold["imported_bodies"].items() if copy in bodies}
    assert set(generic["checked"]) == {"wire_copy"}
    assert set(generic["objects"]) == importers
    readers(lib, "big", 8)
    wire.write_text(wire.read_text().replace("index:word", "val index:word", 1))
    interface, lib = build("signature")
    assert set(interface["admitted_packages"]) >= {"wire@1", "guarded@1", "direct@1"}
    readers(lib, "big", 8)
    # Changing a public formal invalidates both callers. A failed build leaves
    # their last successful executable and cache generation usable.
    last = lib.read_bytes()
    wire.write_text(wire.read_text().replace("index:word", "index:word extra:word", 1))
    reason = invoke(app, cache, "build", "-o", lib, success=False)
    assert lib.read_bytes() == last and reason
    wire.write_text(original)
    restored, lib = build("restored")
    readers(lib, "little", 4)
    for client in ("direct", "guarded"):
        m = source/client/"vive.toml"
        m.write_text(m.read_text().replace('path = "../wire"', 'artifact = "../../wire.vpkg"'))

    # These clients have only an interface and a native object. An exact load
    # summary lets both compile their own fallible read at the original call.
    invoke(source/"wire", cache, "pack", "-o", work/"wire.vpkg")
    with ZipFile(work/"wire.vpkg") as ar:
        members = json.loads(ar.read("interface.json"))["members"]
        i = next(i for i, m in enumerate(members) if m["signature"]["name"] == "wire_read")
        assert f"bodies/{i}.json" not in ar.namelist()
    _, lib = build("summarized", "--emit-dir", work/"summarized-c")
    readers(lib, "little", 4)
    def reader_sites(directory):
        return {row["procedure"]: row["proved"] for row in json.loads((directory/"bounds.json").read_text())
                if row["width"] == 4}
    fitted = reader_sites(work/"summarized-c")
    assert any("guarded" in n and decision for n, decision in fitted.items()), fitted
    assert any("direct" in n and not decision for n, decision in fitted.items()), fitted

    invoke(source/"wire", cache, "pack", "-o", work/"wire.vpkg", "--no-summaries")
    with ZipFile(work/"wire.vpkg") as ar:
        meta = json.loads(ar.read("interface.json"))
        reader = next(i for i, m in enumerate(meta["members"]) if m["signature"]["name"] == "wire_read")
        assert f"bodies/{reader}.json" not in ar.namelist()
        assert "optimization.json" not in ar.namelist()
    shutil.rmtree(source/"wire")
    binary, lib = build("opaque", "--emit-dir", work/"opaque-c")
    assert not reader_sites(work/"opaque-c")
    readers(lib, "little", 4)
    # The archive retains generic bodies for specialization by either caller.
    assert all(name == copy for bodies in binary["imported_bodies"].values() for name in bodies)
    assert not any("wire_5f_read" in name for name in binary["objects"])
    thin, lib = build("thin", "--thinlto", "--cc", "clang")
    readers(lib, "little", 4)
    for name in ("guarded", "direct"):
        invoke(source/name,cache,"pack","-o",work/(name+".vpkg"))
        shutil.rmtree(source/name)
    (app/"vive.toml").write_text((app/"vive.toml").read_text().replace(
        'path = "../guarded"', 'artifact = "../../guarded.vpkg"').replace(
        'path = "../direct"', 'artifact = "../../direct.vpkg"'))
    diamond, lib = build("binary-diamond")
    readers(lib, "little", 4)
    assert len(diamond["objects"]) <= 2
    return cold, clean, private, order, generic, binary, thin


def ownership(work):
    owner, client = work/"owner", work/"caller"
    owner.mkdir()
    client.mkdir()
    (owner/"vive.toml").write_text('[package]\nname="owners"\nversion="1"\n')
    (client/"vive.toml").write_text('[package]\nname="caller"\nversion="1"\n[dependencies]\nowners={path="../owner"}\n')
    consume = owner/"lib.vive"
    consume.write_text("proc consume in token:owner x:word ok x err token x\n  drop token\n  return ok\nend\n")
    (client/"lib.vive").write_text("proc finish in token:owner x:word ok x err x\n  call consume token x ?\n  return ok\nend\n")
    cache = work/"ownership-cache"
    invoke(client,cache,"check")
    consume.write_text(consume.read_text().replace("  drop token", "  eq x 0 else refuse\n  drop token")
                       .replace("end\n","refuse: return err\nend\n"))
    failure = invoke(client,cache,"check",success=False)
    assert "finish" in failure and "token" in failure, failure


def partial_write(work):
    provider, client = work/"getter", work/"observer"
    provider.mkdir()
    client.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="getter"\nversion="1"\n')
    (provider/"lib.vive").write_text("""proc read in data:bytes count:word out?:word ok = out err =
  locals value:word
  bytes.load value data 0 ?
  add count count 1
  eq count 1 ?
  add out value count
  return ok
end
proc remember in slot:owner x:word ok = err =
  owner.store slot 0 x ?
  return ok
end
private proc field in data:mutbytes value:word ok = err =
  bytes.write data 1 u16be value ?
  return ok
end
proc header in value:word data:mutbytes ok = err =
  call field data value ?
  return ok
end
proc mark in row:mutbytes mode:word ok = err =
  bytes.store row 0 42 else failed
  eq mode 0 -> done failed
done: return ok
failed: fault
end
""")
    manifest = ('''[package]
name="observer"
version="1"
[exports]
observe="vive_observe"
copy="vive_copy_header"
stamp="vive_stamp"
[dependencies]
getter={SOURCE}
''')
    (client/"lib.vive").write_text("""proc observe in data:bytes out?:word ok = out err =
  locals first:word second:word count:word
  set count 0
  call read data count first ?
  call read data count second -> unexpected refused
unexpected: set out second
  return ok
refused: add out first count
  return ok
end
proc copy in src:bytes dst:mutbytes x:word ok = err =
  locals slot:owner prefix:word value:word
  owner.new slot 1 ?
  call remember slot x else discard
  owner.load value slot 0 else discard
  drop slot
  bytes.load prefix src 0 ?
  bytes.store dst 0 prefix ?
  call header value dst ?
  return ok
discard: drop slot
  return err
end
proc stamp in row:mutbytes off:word mode:word ok = err =
  call mark row[off,1] mode -> done missed
done: bytes.store row 0 91 ?
  return ok
missed: return ok
end
""")
    cache = work/"getter-cache"
    invoke(provider, cache, "pack", "-o", work/"getter.vpkg")
    for mode, dependency in (("source", 'path="../getter"'), ("archive", 'artifact="../getter.vpkg"')):
        (client/"vive.toml").write_text(manifest.replace("SOURCE", dependency))
        library = work/(mode+"-getter.so")
        emitted = work/(mode+"-getter")
        invoke(client, cache, "build", "-o", library, "--emit-dir", emitted)
        image = ctypes.CDLL(str(library))
        fn = image.vive_observe
        word = ctypes.c_uint64
        fn.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        value = word(73)
        assert not fn(b"", 0, ctypes.byref(value)) and value.value == 73
        assert fn(b"A", 1, ctypes.byref(value)) and value.value == ord("A")+1+2
        copy = image.vive_copy_header
        copy.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t, word]
        copy.restype = ctypes.c_bool
        for n, v, result in [(3, 0x4243, b"ABC"), (2, 0x4243, b"A.."), (3, 65536, b"A..")]:
            data = ctypes.create_string_buffer(b"...")
            assert copy(b"A", 1, data, n, v) == (result == b"ABC")
            assert data.value == result
        sites = json.loads((emitted/"bounds.json").read_bytes())
        assert any("copy" in row["procedure"] and row["width"] == 2 for row in sites)
        # A failed window skips the worker. A fault keeps its write and skips both caller exits.
        stamp = image.vive_stamp
        stamp.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, word]
        stamp.restype = ctypes.c_bool
        for offset, fail, ok, expected in [(1, 0, True, [91, 42]), (2, 0, True, [7, 8]), (1, 1, False, [7, 42])]:
            row = (ctypes.c_uint8 * 2)(7, 8)
            assert stamp(row, 2, offset, fail) == ok and list(row) == expected


def name_lookup(work):
    steps, caller, cache = work/"steps", work/"lane", work/"lane-cache"
    for pkg in (steps, caller):
        pkg.mkdir()
        (pkg/"vive.toml").write_text(f'[package]\nname="{pkg.name}"\nversion="1"\n')
    with (caller/"vive.toml").open("a") as f:
        f.write('[dependencies]\nsteps={path="../steps"}\n')
    (caller/"lib.vive").write_text("""places: word
private fn step(x) -> value = x +% 1
namespace lane
fn observe(x) -> value = step(x)? +% min(x, 1)
""")

    def observe(cache):
        return invoke(caller, cache, "run", "--entry", "lane_observe", "--inputs", "9")["result"]

    lib = steps/"lib.vive"
    lib.write_text("places: word\nfn other(x) -> value = x\n")
    assert observe(cache) == 11
    # The dependency supplies an exact name for min, while the short step
    # still belongs to the caller's lexical scope.
    lib.write_text(lib.read_text() + "fn lane_step(x) -> value = x +% 2\nfn min(x, y) -> value = x\n")
    assert observe(cache) == observe(work/"lane-cold") == 19

    # Edited defaults must reach both an omitted input and a constructed field.
    (caller / "lib.vive").write_text("""places: word
type Input = Byte
private fn value(inc:Input=1) -> :Byte = inc
fn lane_observe(x) =>
  item := Request(payload: x)
  return bias(item.payload)? +% bias(x, value()?)? +% word(item.fee)
""")
    for n, fee in ((3, 2), (7, 2), (7, 5), (3, 2)):
        lib.write_text(f"""places: word
type Byte = u8
struct Request fee:Byte={fee} payload:word
fn bias(x, delta:Byte={n}) => x +% word(delta)
""")
        assert observe(cache) == 19 + n + fee
    invoke(steps, cache, "pack", "-o", work / "steps.vpkg")
    manifest = caller / "vive.toml"
    manifest.write_text(manifest.read_text().replace('path="../steps"', 'artifact="../steps.vpkg"')
                        + '[exports]\nlane_observe="vive_observe"\n')
    shutil.rmtree(steps)
    out = work / "defaults.so"
    invoke(caller, cache, "build", "-o", out)
    fn = ctypes.CDLL(str(out)).vive_observe
    value = ctypes.c_uint64(0)
    assert fn(ctypes.c_uint64(9), ctypes.byref(value)) and value.value == 24

    # The declared range is checked even when the caller supplies every input.
    src = caller / "lib.vive"
    src.write_text(src.read_text().replace("inc:Input=1", "inc:Input=256").replace("value()?", "value(1)?"))
    assert "default 256" in invoke(caller, cache, "check", success=False)


def logical_results(work):
    provider, app, cache = work/"update", work/"counter", work/"counter-cache"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="update"\nversion="1"\n')
    step = provider/"lib.vive"
    step.write_text("""places: word
fn step(?right, edit count, ?left) -> left right ! left
  count +%= 1
  left = count
  guard count < 10
  right = 7
""")
    (app/"lib.vive").write_text("""places: word
fn observe(n) -> first second count
  count = n
  first, second = 3, 5
  on fail return
  first, second = step(edit count)?
""")
    manifest = '[package]\nname="counter"\nversion="1"\n[exports]\nobserve="vive_observe"\n[dependencies]\n'
    invoke(provider, cache, "pack", "-o", work/"update.vpkg")
    for mode, dependency in (("source", 'path="../update"'), ("archive", 'artifact="../update.vpkg"')):
        config = manifest + 'update={' + dependency + '}\n'
        (app/"vive.toml").write_text(config.replace('observe="vive_observe"', 'step="vive_step"'))
        error = invoke(app, cache, "build", "-o", work/"step.so", success=False)
        assert "edit input" in error, error
        (app/"vive.toml").write_text(config)
        out = work/(mode+"-counter.so")
        invoke(app, cache, "build", "-o", out)
        fn = ctypes.CDLL(str(out)).vive_observe
        word = ctypes.c_uint64
        fn.restype = ctypes.c_bool
        for n, expected in [(1, (2, 7, 2)), (9, (10, 5, 10))]:
            fields = [word() for _ in expected]
            assert fn(word(n), *(ctypes.byref(v) for v in fields))
            assert tuple(v.value for v in fields) == expected
        if mode == "source":
            # Returning a consumed count on both exits has the same physical
            # frame as editing it. The caller now requires a move and three bindings.
            step.write_text(step.read_text().replace('edit count', 'take count').replace(
                '-> left right ! left', '-> count left right ! count left'))
            invoke(app, cache, "check", success=False)
            shutil.rmtree(provider)


def split_frames(work):
    cuts, user = work/"cuts", work/"lend"
    cuts.mkdir()
    user.mkdir()
    (cuts/"vive.toml").write_text('[package]\nname="cuts"\nversion="1"\n')
    (cuts/"lib.vive").write_text("proc visit in left:mutslice<word> right:mutslice<word> out?:word ok = out err =\n  slice.len out right\n  return ok\nend\n")
    (user/"vive.toml").write_text('[package]\nname="lend"\nversion="1"\n[dependencies]\ncuts={artifact="../cuts.vpkg"}\n')
    (user/"lib.vive").write_text("proc split_reader in data:buffer<word> cut:word out?:word ok = out err =\n  split.call visit data cut out ?\n  return ok\nend\n")
    cache = work/"cuts-cache"
    invoke(cuts,cache,"pack","-o",work/"cuts.vpkg")
    shutil.rmtree(cuts)
    result = invoke(user,cache,"check")
    assert "split_reader" in result["checked"]


def host_grants(work):
    provider, app = work/"provider", work/"importer"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="provider"\nversion="1"\n[native]\ntrust=["provider@1/lib.vive"]\n')
    (provider/"lib.vive").write_text("""places: word
pub extern c threadsafe read_pair n -> first second = external_provider
method sum<P> in n:word out?:word ok = out err =
record Concurrent
record Local

private fn add n -> out
  a,b = read_pair(n)?
  return a +% b

private fn local n -> out
  fault()

bind sum<Concurrent> add
bind sum<Local> local

private fn dispatch<P> val n -> out
  invoke sum<P> n out ?

fn public_leaf n -> out
  invoke dispatch<Concurrent> n out ?
""")
    (app/"vive.toml").write_text('[package]\nname="importer"\nversion="1"\n[dependencies]\nprovider={artifact="../provider.vpkg"}\n[exports]\ncall_leaf="vive_call_leaf"\n')
    (app/"lib.vive").write_text("""fn call_leaf(n:word) -> out:word
  parallel public_leaf(n, first) | public_leaf(n, second) ?
  guard first == second
  return first
""")
    cache = work/"provider-cache"
    invoke(provider,cache,"pack","--no-summaries","-o",work/"provider.vpkg")
    reason = invoke(app,cache,"build",success=False)
    assert "requires host grant" in reason and "provider@1/lib.vive" in reason, reason
    # Export the packed provider directly and through the archived caller.
    with (app/"vive.toml").open("a") as manifest:
        manifest.write('read_pair="vive_read_pair"\n[native]\ntrust=["provider@1/lib.vive"]\n')
    obj = work/"provider.o"
    subprocess.run(["cc", "-fPIC", "-x", "c", "-c", "-", "-o", obj], check=True, text=True, input="""#include <stdint.h>
_Bool external_provider(uint64_t n, uint64_t *a, uint64_t *b) {
    *a = n;
    *b = n + 1;
    return n != 0;
}
""")
    lib = ctypes.CDLL(invoke(app,cache,"build","--provider-object",obj)["output"])
    word = ctypes.c_uint64
    a, b = word(), word()
    lib.vive_read_pair.restype = lib.vive_call_leaf.restype = ctypes.c_bool
    pair = ctypes.byref(a), ctypes.byref(b)
    assert lib.vive_read_pair(word(5), *pair) and (a.value, b.value) == (5, 6)
    assert not lib.vive_read_pair(word(0), *pair) and (a.value, b.value) == (5, 6)
    assert lib.vive_call_leaf(word(5), ctypes.byref(a)) and a.value == 11

    # The same ABI and concurrent-call grant cannot discharge isolation once
    # a private implementation starts using the host. Exercise an opaque
    # package replacement against an already admitted client.
    original = (provider / "lib.vive").read_text()
    (app / "lib.vive").write_text("""fn call_leaf(n:word) -> out:word
  isolated public_leaf n out ?
""")
    (provider / "lib.vive").write_text(original.replace("a,b = read_pair(n)?", "a = n\n  b = n + 1"))
    invoke(provider, cache, "pack", "--no-summaries", "-o", work / "provider.vpkg")
    invoke(app, cache, "check")
    (provider / "lib.vive").write_text(original)
    invoke(provider, cache, "pack", "--no-summaries", "-o", work / "provider.vpkg")
    reason = invoke(app, cache, "check", success=False)
    assert "isolated call" in reason and "public_leaf" in reason, reason


def policies(work):
    """Invalidate a guarded or certified client after an opaque worker changes."""
    provider, app = work/"effects", work/"checked"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="effects"\nversion="1"\n[native]\ntrust=["effects@1/lib.vive"]\n')
    (app/"vive.toml").write_text('[package]\nname="checked"\nversion="1"\n[dependencies]\neffects={artifact="../effects.vpkg"}\n')
    original = """record Pair fd:word peer:word
extern c threadsafe flush(id:word) = external_flush effect sync@id
extern c threadsafe acquire(id:word) = external_lock effect lock.acquire@id
extern c threadsafe release(id:word) = external_unlock effect lock.release@id
fn public_leaf(edit pair:Pair)
  id = pair.fd
  invoke flush(id)?
fn protected(id:word)
  invoke acquire(id)?
  invoke release(id) either
pub extern c threadsafe open() -> id:word = new_queue effect channel.open@id
extern c threadsafe send(id:word) = put effect channel.select@id
extern c threadsafe recv(id:word) = get effect channel.offer@id
fn sender(tx:word,rx:word)
  send tx ?
  send tx ?
  recv rx ?
  recv rx ?
fn peer(tx:word,rx:word)
  recv rx ?
  send tx ?
  recv rx ?
  send tx ?
"""
    (app/"lib.vive").write_text("""method action<T> in pair:Pair ok = err =
record Local
bind action<Local> public_leaf
proc guard<T> in pair:Pair ok = err =
  call.permit[sync@pair.fd] action<T> pair ?
  return ok
end
fn barrier(edit pair:Pair)
  invoke guard<Local>(pair)?
fn lock(id:word)
  invoke protected(id)?
fn caller [deadlock_free](id:word)
  invoke lock(id)?
fn network [deadlock_free]()
  invoke open(a)?
  invoke open(b)?
  parallel sender(a,b) | peer(b,a) either
""")
    cache = work/"resource-cache"
    def pack(body):
        (provider/"lib.vive").write_text(body)
        invoke(provider, cache, "pack", "--no-summaries", "-o", work/"effects.vpkg")
    pack(original)
    invoke(app, cache, "check")
    for alternative, reason in [
        (original.replace("pair.fd","pair.peer"), "outside the permitted resources"),
        (original.replace("  invoke release(id) either","  return"), "worker returns while holding a lock"),
        (original[:original.index("fn peer")] + "fn peer(tx:word,rx:word)\n  sender tx rx ?\n", "circular wait"),
    ]:
        pack(alternative)
        diagnostic = invoke(app, cache, "check", success=False)
        assert reason in diagnostic, diagnostic


def shared_banks(work):
    # Both versions need banks. Only the second writes to a shared
    # formal, so the already admitted window caller must be rechecked.
    provider, app = work/"banked", work/"windows"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="banked"\nversion="1"\n')
    (app/"vive.toml").write_text('[package]\nname="windows"\nversion="1"\n[dependencies]\nbanked={artifact="../banked.vpkg"}\n')
    (app/"lib.vive").write_text("""record Choice
bind deliver<Choice> split
proc client in x:mutbytes scratch:bytes ok = err =
  call windows<Choice> x scratch ?
  return ok
end
""")
    cache = work/"bank-cache"
    for home in ("scratch", "view"):
        (provider/"lib.vive").write_text(f"""method deliver<T> in a:mutbytes b:mutbytes scratch:bytes ok = err =
proc windows<T> in x:mutbytes scratch:bytes ok = err =
  call deliver<T> x[0,1] x[1,1] scratch ?
  return ok
end
private proc store in view:mutbytes scratch:bytes ok = err =
  save {home} 19
  return ok
end
proc split in a:mutbytes b:mutbytes scratch:bytes ok = err =
  call store b scratch ?
  return ok
end
""")
        invoke(provider, cache, "pack", "--no-summaries", "-o", work/"banked.vpkg")
        if home == "scratch":
            invoke(app, cache, "check")
        else:
            for store in (cache, work/"bank-fresh"):
                reason = invoke(app, store, "check", success=False)
                assert "shares its auxiliary bank" in reason and "split.b" in reason, reason


def reordered_records(work):
    app, cache = work/"sizes", work/"size-cache"
    app.mkdir()
    (app/"vive.toml").write_text('[package]\nname="sizes"\nversion="1"\n')
    src = app/"lib.vive"
    item = "record Item id:word derive copy forget\n"
    wrapper = "record Box<T> value:word derive copy forget\n"
    body = "proc size in n?:word ok = n err =\n  type.size n Box<Item>\n  return ok\nend\n"
    src.write_text(item + wrapper + body)
    invoke(app, cache, "check")
    src.write_text(wrapper + item + body)
    assert invoke(app, cache, "check")["reused"] == ["size"]
    # The layout is unchanged, but Item is still a dependency through the phantom argument.
    src.write_text(wrapper + item.replace("word", "u8") + body)
    assert invoke(app, cache, "check")["checked"] == ["size"]


def propagated_effect(work):
    leaf, client = work/"leaf", work/"forwarder"
    leaf.mkdir()
    client.mkdir()
    (leaf/"vive.toml").write_text('[package]\nname="leaf"\nversion="1"\n')
    (client/"vive.toml").write_text('[package]\nname="forwarder"\nversion="1"\n[dependencies]\nleaf={path="../leaf"}\n')
    source = leaf/"lib.vive"
    source.write_text("proc touch in data:mutbytes lookup:bytes idx:word ok = err =\n  locals tmp:word\n  bytes.load tmp lookup idx ?\n  bytes.load tmp data idx ?\n  return ok\nend\n")
    (client/"lib.vive").write_text("proc forward in data:mutbytes lookup:bytes idx:word ok = err =\n  call touch data lookup idx ?\n  return ok\nend\n")
    cache = work/"effects-cache"
    before = invoke(client,cache,"interface")["optimization"]["forward"]["during"]
    assert not before["writes"]
    source.write_text(source.read_text().replace("bytes.load tmp data idx", "bytes.store data idx tmp"))
    changed = invoke(client,cache,"check")
    assert changed["checked"] == ["touch"] and changed["refreshed_packages"] == ["forwarder@1"], changed
    after = invoke(client,cache,"interface")["optimization"]["forward"]["during"]
    assert after["writes"] == 1
    # Reopening a refreshed body can reuse its frame. Moving it must still
    # update the located declaration that an archive consumer opens.
    path = client/"lib.vive"
    forward = path.read_text()
    sibling = forward.replace("proc forward ", "proc sibling ")
    archive = work/"forward.vpkg"
    for line, text in ((2, forward + sibling), (6, sibling + forward)):
        path.write_text(text)
        report = invoke(client,cache,"pack","--body","forward","-o",str(archive))
        assert "forward" in report["reused"]
        with ZipFile(archive) as z:
            members = json.loads(z.read("interface.json"))["members"]
            i = next(i for i, m in enumerate(members) if m["signature"]["name"] == "forward")
            body = json.loads(z.read(f"bodies/{i}.json"))
            assert body["decl"]["body"][0]["location"] == f"forwarder@1/lib.vive:{line}"


def resident_queue(work):
    src = shutil.copytree(HERE/"queue", work/"queue-source")
    source = src/"lib.vive"
    original = source.read_text()
    source.write_text(original.replace("put ..Update", "put self:&Self, ..Update", 1))
    failed = invoke(src, work/"queue-cache", "emit", "-o", work/"headers", success=False)
    assert "duplicate parameter or output" in failed, failed
    # A signature edit joins and leaves the group while the other workers stay cached.
    for shared in (False, True, False):
        source.write_text(original.replace("slots<Other>", "slots<Queue>") if shared else original)
        kind, library = ("shared", "queue.so") if shared else ("static", "queue.a")
        invoke(src, work/"queue-cache", "build", "--header", work/"queue.h", "--kind", kind, "-o", work/library)
        invoke(src, work/"queue-cache", "emit", "-o", work/"headers")
        includes = ["-I", work, "-I", work/"headers", "-I", ROOT/"core/runtime"]
        subprocess.run(["cc", "-std=c11", *includes, "-c", src/"frames.c", "-o", work/"frames.o"], check=True)
        subprocess.run(["c++", "-std=c++20", *includes,
                        src/"client.cc", src/"length.cc", work/"frames.o", work/library, f"-Wl,-rpath,{work}",
                        "-o", work/"queue"], check=True)
        subprocess.run([work/"queue", *(["shared"] if shared else [])], check=True)

    # Even inline projections must be legal C and need no link when unused.
    for cc, language, standard in [("cc", "c", "c11"), ("c++", "c++", "c++17")]:
        subprocess.run([cc, "-std=" + standard, "-O0", "-I", ROOT/"core/runtime",
                        "-include", work/"queue.h", "-x", language, "-", "-o", work/"unused"],
                       input=b"int main(void) { return 0; }", check=True)
    image = src/"image.vive"
    original = image.read_text()
    image.write_text(original.replace("print_number(job:ref<Print>)", "print_number(job:Print)"))
    assert "needs a reference" in invoke(src, work/"queue-cache", "emit", "-o", work/"headers", success=False)
    image.write_text(original)
    jobs = src/"jobs.vive"
    jobs.write_text(jobs.read_text().replace(", (Sweep, last)", ""))
    assert "missing Sweep" in invoke(src, work/"queue-cache", "check", success=False)


def saved_move(work):
    src = work/"saved-move"
    src.mkdir()
    (src/"vive.toml").write_text('[package]\nname="banks"\nversion="1"\n[bin]\nsaved="main"\n')
    (src/"lib.vive").write_text("""proc relay in src:f64 dst?:f64 ok dst err =
  move src dst
  return ok
end

proc main in - ok - err -
  locals src:f64 dst:f64 value:word
  fp.of_word src 12
  save src 42
  call relay src dst ?
  restore value dst ?
  eq value 42 ?
  return ok
end
""")
    exe = work/"saved"
    invoke(src, work/"banks-cache", "build", "--bin", "saved", "-o", exe)
    subprocess.run([exe], check=True)

    # Swapping private values alone cannot observe a caller's saved stack.
    (src/"vive.toml").write_text('[package]\nname="banks"\nversion="1"\n[exports]\nrotate="vive_rotate"\n')
    (src/"lib.vive").write_text("""private fn swap(a b:f32) -> x y:f32
  x = b
  y = a

fn rotate(a b:f32) -> result:f32
  let x y:f32
  x, y = swap(a, b)?
  x, y = swap(x, y)?
  result = x
""")
    report = invoke(src, work/"banks-cache", "emit", "-o", work/"rotated")
    assert not report["runtime"], report
    library = work/"rotated.so"
    invoke(src, work/"banks-cache", "build", "-o", library)
    rotate = ctypes.CDLL(str(library)).vive_rotate
    bits = ctypes.c_uint32
    rotate.argtypes = [bits, bits, ctypes.POINTER(bits)]
    rotate.restype = ctypes.c_bool
    result = bits()
    assert rotate(0x7f800001, 0x80000000, ctypes.byref(result))
    assert result.value == 0x7f800001

    # A local owner starts with empty banks. Editing the caller to save a word
    # changes its shared callee's move. The state entry also calls `answer`,
    # which carries no banks and must not connect the two entries.
    class Item(ctypes.Structure):
        _fields_ = [("value", ctypes.c_uint64)]

    with (src/"vive.toml").open("a") as manifest:
        manifest.write('remember="vive_remember"\nrelay="vive_relay"\n')
    product = """places: word
record Item repr C value:word derive copy forget
fn answer -> value
  value = 42
proc remember in state:slots<word> ok = err =
  locals value:word
  call answer value ?
  slots.reserve state 1 ?
  slots.put state 0 value ?
  return ok
end
fn relay(take src:Item) -> dst:Item
  move src dst
fn rotate(take src:Item) -> dst:Item
  let marker:word, local:owner
  invoke answer marker ?
  if try owner.new(local, marker)
    marker = local.len
    drop local
"""
    call = "  invoke relay src dst ?\n"
    saved = "  save src marker\n" + call + """  let got:word
  restore got dst else undo
  eq got 42 else undo
  return
  undo:
  drop(dst)
  fail
"""
    for name, body in [("plain", call), ("saved", saved), ("restored", call)]:
        (src/"lib.vive").write_text(product + body)
        report = invoke(src, work/"banks-cache", "emit", "-o", work/f"{name}-product")
        assert bool(report["runtime"]) == (name == "saved"), report
        library = work/f"{name}.so"
        invoke(src, work/"banks-cache", "build", "-o", library)
        move = ctypes.CDLL(str(library)).vive_rotate
        move.argtypes = [Item, ctypes.POINTER(Item)]
        move.restype = ctypes.c_bool
        result = Item()
        assert move(Item(13), ctypes.byref(result)) and result.value == 13


def loop_helpers(work):
    src = work/"repeated"
    src.mkdir()
    (src/"vive.toml").write_text('[package]\nname="repeated"\nversion="1"\n[exports]\ntotal="vive_total"\n')
    (src/"lib.vive").write_text("""import delta.vive
places: word
fn total n -> result
  sum = 0
  for i in 0..n
    sum += delta(i)?
  return sum
""")
    for step in (1, 3):
        (src/"delta.vive").write_text(f"places: word\nfn delta n -> value = n +% {step}\n")
        lib = work/f"total-{step}.so"
        stats = invoke(src, work/"total-cache", "build", "-o", lib)
        assert any(stats["imported_bodies"].values())
        total = ctypes.CDLL(str(lib)).vive_total
        word = ctypes.c_uint64
        total.argtypes, total.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
        out = word()
        assert total(5, ctypes.byref(out)) and out.value == 10 + 5*step


def literal_objects(work):
    work = work / "table-objects"
    work.mkdir()
    data, app, cache = (work / name for name in ("literal", "readers", "literal-cache"))
    data.mkdir()
    app.mkdir()
    (data/"vive.toml").write_text('[package]\nname="literal"\nversion="1"\n')
    source = data/"lib.vive"
    exports = 'read="vive_read"\nbump="vive_bump"\nsecond="vive_second"\n'
    manifest = f'[package]\nname="readers"\nversion="1"\n[exports]\n{exports}[dependencies]\n'
    (app/"vive.toml").write_text(manifest + 'literal={path="../literal"}\n')
    (app/"lib.vive").write_text("""fn read val i:word -> out:word
  invoke prices i ?
  return i
fn bump val i:word -> out:word
  invoke prices i ?
  return i + 1
fn second() -> out:word
  let i:word = 1
  invoke prices i ?
  return i
""")

    def observe(step, values, reader=app):
        path = work/f"reads-{step}.so"
        stats = invoke(reader, cache, "build", "-o", path)
        lib = ctypes.CDLL(str(path))
        word = ctypes.c_uint64
        for inc, fn in enumerate((lib.vive_read, lib.vive_bump)):
            fn.argtypes, fn.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
            out = word(987)
            assert not fn(len(values), ctypes.byref(out)) and out.value == 987
            for i, v in enumerate(values):
                assert fn(i, ctypes.byref(out)) and out.value == v + inc
        lib.vive_second.argtypes, lib.vive_second.restype = [ctypes.POINTER(word)], ctypes.c_bool
        out = word(987)
        ok = lib.vive_second(ctypes.byref(out))
        if len(values) > 1:
            assert ok and out.value == values[1]
        else:
            assert not ok and out.value == 987
        return set(stats["objects"])

    rows = [3, 65535]
    larger = [2**40, 1]
    edits = [(16, rows), (16, [9, 7]), (16, rows), (64, larger), (64, [*larger, 12]), (64, larger[:1]), (16, rows)]
    for step, (width, values) in enumerate(edits):
        source.write_text(f'table prices u{width}\n  {" ".join(map(str, values))}\nend\n')
        changed = observe(step, values)
        if step in (1, 2):
            assert not {"vive_read", "vive_bump"} & changed
    invoke(app, cache, "pack", "-o", work/"readers.vpkg")
    invoke(data, cache, "pack", "-o", work/"prices.vpkg")
    source.unlink()
    (app/"vive.toml").write_text(manifest + 'literal={artifact="../prices.vpkg"}\n')
    observe("archive", rows)

    # Exporting prices selects the live definition alongside the packed readers.
    consumer = work/"replacement"
    consumer.mkdir()
    (consumer/"vive.toml").write_text(
        '[package]\nname="replacement"\nversion="1"\nsources=[]\n'
        f'[exports]\nprices="vive_prices"\n{exports}'
        '[dependencies]\nreaders={artifact="../readers.vpkg"}\nliteral={path="../literal"}\n')
    source.write_text(f"table prices u64\n  {larger[0]}\nend\n")
    observe("replacement", larger[:1], consumer)



def transpose_providers(work):
    data = bytes((i * 137 + (i >> 4) + (i >> 9)) & 255 for i in range(8192))
    u64 = ctypes.c_uint64

    for provider in ("transpose", "native/transpose"):
        native = provider.startswith("native/")
        src = work / provider
        src.mkdir(parents=True)
        (src/"lib.vive").write_text("""
places: word
fn panel(edit dst:mutbytes, src:bytes, first item side sp dp group span)
  layout = ColumnPanelLayout(item, side, sp, dp, group, span)
  load_transposed_panel(..)?
""")
        manifest = src/"vive.toml"
        cfg = ('[package]\nname="matrix"\nversion="1"\n'
               f'[dependencies]\nstd={{modules=["{provider}"]}}\n'
               '[exports]\ntranspose_matrix="vive_transpose"\npanel="vive_panel"\n')
        path = src/"matrix.so"
        if native:
            cfg += 'transpose_strips="vive_strips"\n'
            manifest.write_text(cfg)
            error = invoke(src, src/"cache", "build", "-o", path, success=False)
            assert "asm-module" in error and "std@1/native/transpose.vive" in error
            cfg += '[native]\ntrust=["asm:std@1/native/transpose.vive"]\n'
        manifest.write_text(cfg)
        invoke(src, src/"cache", "build", "-o", path)
        lib = ctypes.CDLL(str(path))

        def call(fn, size, source, *args):
            dst = ctypes.create_string_buffer(b"\xff" * size, size)
            fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t] * 2 + [u64] * len(args)
            fn.restype = ctypes.c_bool
            ok = fn(dst, size, source, len(source), *args)
            return ok, dst.raw

        def columns(source, size, width, sp, dp, rows, cols):
            out = bytearray(b"\xff" * size)
            for col in range(cols):
                for row in range(rows):
                    a, b = sp * row + col * width, dp * col + row * width
                    if a + width > len(source) or b + width > size:
                        return False, out
                    out[b:b+width] = source[a:a+width]
            return True, out

        for width in (1, 2, 4, 8):
            args = 133, 147, 16, 17, width
            for n in (2261, 743):
                assert call(lib.vive_transpose, n, data, *args) == columns(data, n, width, 147, 133, 16, 17)
            rows = 67
            for parts in (1, 2, 4):
                sp, dp = parts * width, rows * width + 7
                for active in range(1, parts + 1):
                    last = (rows - 1) * sp + active * width
                    for n in (rows * sp, last, last - 1):
                        expected = columns(data[:n], dp * active, width, sp, dp, rows, active)
                        assert call(lib.vive_transpose, dp * active, data[:n], dp, sp, rows, active, width) == expected
        packed = ((3, 1), (3, 2), (3, 4), (6, 1), (6, 2), (8, 1), (12, 1))
        shapes = [(cols, width, 32 // width + 1, cols * width) for cols, width in packed]
        # Pack byte planes with an odd number of pixels and source padding.
        shapes.extend((37, 1, planes, 41) for planes in (2, 3, 4, 8))
        shapes.extend((37, width, 1, 0) for width in (1, 2, 4, 8))
        # Split pairs and triples shorter than a full native block.
        shapes.extend(((2, 1, 37, 2), (3, 1, 11, 3)))
        # Padded input and incomplete tiles on both edges.
        shapes.extend((cols, 1, 273, cols + 6) for cols in (7, 15, 23))
        for cols, width, rows, sp in shapes:
            used = rows * width
            last = (rows - 1) * sp + cols * width
            for dp in (used, used + 3, used - 1):
                end = dp * (cols - 1) + used
                for n, z in ((last, end), (last - 1, end), (last, end - 1)):
                    expected = columns(data[:n], z, width, sp, dp, rows, cols)
                    assert call(lib.vive_transpose, z, data[:n], dp, sp, rows, cols, width) == expected
        # The first sixteen columns of an eight-row block fit. The
        # ordinary operation stops in its first column on the short row.
        source = data[:457]
        args = 43, 60, 15, 26, 2
        assert call(lib.vive_transpose, 1105, source, *args) == columns(source, 1105, 2, 60, 43, 15, 26)
        words = b"".join(i.to_bytes(8, "little") for i in range(32))
        assert call(lib.vive_transpose, 88, words, 8, 64, 4, 8, 8) == columns(words, 88, 8, 64, 8, 4, 8)
        if native:
            # A refused first strip on a portable host publishes no cells.
            present, overlap = call(lib.vive_strips, 88, words, 8, 64, 4, 8, 8)
            if present:
                assert overlap == b"".join(i.to_bytes(8, "little") for i in (0, 1, *range(16, 24), 31))
                # Large dimensions still publish the complete strips that fit.
                huge = 2**64 - 1
                assert call(lib.vive_strips, 2048, data[:256], 16, 32, 8, huge, 2) == (
                    False, columns(data[:256], 2048, 2, 32, 16, 8, 16)[1])
                assert call(lib.vive_strips, 2048, data[:64], 256, 0, huge, 8, 8) == (
                    False, columns(data[:64], 2048, 8, 0, 256, 32, 8)[1])
            done = 16 if present else 0
            assert call(lib.vive_strips, 1105, source, *args) == (False, columns(source, 1105, 2, 60, 43, 8, done)[1])

        # Complete groups, padding between groups, cropped rows and a
        # final incomplete group. The third layout transposes 2x2 words.
        for item, side, sp, dp, group, span, first, cols, n in [
            (4, 1, 96, 192, 8, 800, 5, 8, 3251),
            (2, 2, 128, 128, 1, 128, 7, 8, 3333),
            (4, 2, 160, 256, 1, 160, 2, 8, 2017),
            (1, 4, 151, 103, 3, 469, 1, 5, 1875),
            (2, 1, 48, 64, 1, 48, 8, 8, 19),
        ]:
            out = bytearray(cols * dp)
            cell = item * side**2
            for row in range(min(n // span * group, dp // cell)):
                row_base = row // group * span + row % group * sp
                for col in range(cols):
                    for x in range(side):
                        for y in range(side):
                            a = row_base + (first + col) * cell + (x * side + y) * item
                            b = col * dp + row * cell + (y * side + x) * item
                            out[b:b+item] = data[a:a+item]
            args = first, item, side, sp, dp, group, span
            assert call(lib.vive_panel, len(out), data[:n], *args) == (True, out)

def helper_objects(work):
    src, cache = work/"helpers", work/"helper-cache"
    shutil.copytree(HERE/"helpers", src)
    exports = '[exports]\ncompute="vive_compute"\nother="vive_other"\n'
    (src/"vive.toml").write_text('[package]\nname="helpers"\nversion="1"\n' + exports)
    source = src/"lib.vive"
    archive = work/"helpers.vpkg"
    invoke(src, cache, "pack", "-o", archive)
    with ZipFile(archive) as ar:
        members = {m["signature"]["name"].split("@")[0]: m for m in json.loads(ar.read("interface.json"))["members"]}
        symbol = {n: m["abi"]["symbol"] for n, m in members.items()}
        assert set(json.loads(ar.read("package.json"))["objects"]) == {symbol["compute"], symbol["other"]}

    def observe(project, stage, expected, build_cache=cache, n=7):
        path = work/(stage+".so")
        stats = invoke(project, build_cache, "build", "-o", path)
        lib = ctypes.CDLL(str(path))
        word = ctypes.c_uint64
        for name, want in zip(("vive_compute", "vive_other"), expected):
            proc = getattr(lib, name)
            proc.argtypes, proc.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
            out = word(123)
            assert proc(n, ctypes.byref(out)) == (want is not None)
            assert out.value == (123 if want is None else want)
        return set(stats["objects"])

    def wrapper_package(name, targets):
        pkg = work/name
        pkg.mkdir()
        (pkg/"vive.toml").write_text(f'[package]\nname="{name}"\nversion="1"\n[dependencies]\nhelpers={{path="../helpers"}}\n')
        (pkg/"lib.vive").write_text("".join(f"proc {name}_{t} in n:word out?:word ok = out err =\n"
                                           f"  call {t} n out ?\n  return ok\nend\n" for t in targets))
        return pkg

    observe(src, "one-caller", (9, 17))
    # Both compute and twice call bump within one object.
    initial = source.read_text()
    source.write_text(initial.replace("call twice n out ?", "locals next:word\n"
                                      "  call twice n next ?\n  call bump next out ?"))
    assert observe(src, "local-callers", (10, 17)) == {"vive_compute"}
    observe(src, "last-refused", (None, 7), n=2**64 - 3)
    source.write_text(initial.replace("add out n 1\n", "add out n 2\n"))
    assert observe(src, "local-edit", (11, 17)) == {"vive_compute"}
    local = source.read_text()
    source.write_text(local.replace("add out n 10", "call compute n out ?"))
    assert symbol["compute"] in observe(src, "shared-entry", (11, 11))
    source.write_text(local)
    observe(src, "private-entry", (11, 17))
    one = wrapper_package("single", ["compute"])
    invoke(one, cache, "pack", "-o", work/"single.vpkg")
    source.write_text(source.read_text().replace("add out n 10", "call bump n out ?"))
    assert symbol["bump"] in observe(src, "two-callers", (11, 9))

    # The edit to other also changes placement for a distributor that only
    # reaches compute. Both archives must agree on their common native object.
    both = wrapper_package("pair", ["compute", "other"])
    for pkg in (one, both):
        invoke(pkg, cache, "pack", "-o", pkg.with_suffix(".vpkg"))
    diamond = work/"helper-diamond"
    diamond.mkdir()
    (diamond/"vive.toml").write_text('[package]\nname="diamond"\nversion="1"\nsources=[]\n[dependencies]\n'
                                     'single={artifact="../single.vpkg"}\npair={artifact="../pair.vpkg"}\n'
                                     '[exports]\nsingle_compute="vive_compute"\npair_other="vive_other"\n')
    observe(diamond, "distributed-objects", (11, 9), work/"diamond-cache")

    # Request a helper in one caller's existing body closure. A target
    # reached only by the other caller has no effect on this object.
    policy = both/"vive.toml"
    base = policy.read_text() + '[exports]\npair_compute="vive_compute"\npair_other="vive_other"\n'
    base += '[native]\nlocal=["lib.vive#pair_compute"]\n'
    policy.write_text(base)
    observe(both, "local-pair", (11, 9))
    selector = '[native.inline_in]\n"lib.vive#pair_compute"=["helpers@1/lib.vive#{}"]\n'
    policy.write_text(base + selector.format("other"))
    assert not observe(both, "outside-closure", (11, 9))
    policy.write_text(base + selector.format("compute"))
    assert len(observe(both, "inline-dependency", (11, 9))) == 1
    assert not observe(both, "inline-dependency-warm", (11, 9))
    policy.write_text(base + selector.format("missing"))
    assert "unknown native.inline_in worker" in invoke(both, cache, "build", "-o", work/"missing.so", success=False)

    body = both/"lib.vive"
    body.write_text(body.read_text() + "private proc compute in n:word out?:word ok = out err =\n"
                                      "  add out n 1\n  return ok\nend\n")
    policy.write_text(base)
    observe(both, "local-name", (8, 9))
    policy.write_text(base + selector.format("compute"))
    assert not observe(both, "shadowed-name", (8, 9))


    source.write_text(source.read_text().replace("add out n 2", "add out n 3"))
    assert observe(src, "shared-edit", (13, 10)) == {symbol["bump"]}

    # The object for other still calls bump when only compute and its helpers
    # have checked bodies in this consumer.
    invoke(src, cache, "pack", "-o", archive, "--body", "compute", "--body", members["bump"]["signature"]["name"])
    consumer = work/"helper-consumer"
    consumer.mkdir()
    (consumer/"vive.toml").write_text('[package]\nname="consumer"\nversion="1"\nsources=[]\n'
                                      '[dependencies]\nhelpers={artifact="../helpers.vpkg"}\n' + exports)
    assert symbol["bump"] in observe(consumer, "mixed-objects", (13, 10), work/"consumer-cache")

    # A selected host imports a shared helper. Its other caller still uses
    # the external worker. Changing the helper must refresh both copies.
    manifest = src/"vive.toml"
    manifest.write_text(manifest.read_text() + '[native]\nlocal=["vive_compute"]\n')
    hot = source.read_text()
    source.write_text(hot.replace("proc bump in", "proc bump cold in"))
    observe(src, "local-cold", (13, 10))
    source.write_text(hot)
    assert "vive_compute" in observe(src, "local-host", (13, 10))
    source.write_text(source.read_text().replace("add out n 3", "add out n 4"))
    assert observe(src, "local-rebuild", (15, 11)) == {"vive_compute", symbol["bump"]}

    # Only the object that calls a local copy needs a new rendering.
    host = manifest.read_text()
    manifest.write_text(host + 'inline=["lib.vive#bump"]\n')
    assert observe(src, "inline-bump", (15, 11)) == {"vive_compute"}
    # The imported and external copies both refuse without publishing an output.
    assert not observe(src, "inline-reuse", (None, None), n=2**64-1)

    # Give a private caller its own local copies. An edit below that
    # boundary rebuilds the caller and helper without rebuilding either host.
    manifest.write_text(host.replace('local=["vive_compute"]', 'local=["lib.vive#twice"]'))
    observe(src, "private-local", (15, 11))
    assert not observe(src, "private-warm", (15, 11))
    # Give one caller its own hints, including the call from its adapter.
    # The other caller still reaches bump through its separate entry.
    policy = manifest.read_text() + '[native.inline_in]\n"lib.vive#twice" = '
    for stage, workers in [("root", '["twice"]'), ("both", '["twice", "lib.vive#bump"]')]:
        manifest.write_text(policy + workers + "\n")
        assert observe(src, "inline-" + stage, (15, 11)) == {symbol["twice"]}
    assert not observe(src, "inline-twice-reuse", (15, 11))
    body = source.read_text()
    source.write_text(body.replace("add out n 4", "add out n 6"))
    assert observe(src, "private-rebuild", (19, 13)) == {symbol["twice"], symbol["bump"]}
    source.write_text(body)

    # Each worker stays external even inside a same-file local caller.
    manifest.write_text(host + 'separate=["lib.vive#twice bump"]\n')
    observe(src, "shared-boundary", (15, 11))
    source.write_text(body.replace("add out n 4", "add out n 9"))
    assert observe(src, "boundary-edit", (25, 16)) == {symbol["bump"]}
    # A writable first input changes the cross-unit calling convention.
    source.write_text(body.replace("add out n 4", "add n n 3\n  add out n 5"))
    observe(src, "writable-boundary", (23, 15))
    source.write_text(body)
    manifest.write_text(host)

    # Keep one source's workers under their own C compilation flags.
    arithmetic = src/"arithmetic.vive"
    bump, others = source.read_text().split("private proc twice", 1)
    arithmetic.write_text(bump.replace("private proc bump", "proc bump"))
    source.write_text("import arithmetic.vive\nprivate proc twice" + others)
    base = manifest.read_text().replace("[package]", '[package]\nsources=["lib.vive","arithmetic.vive"]')
    manifest.write_text(base + 'separate=["arithmetic.vive"]\n')
    observe(src, "separate", (15, 11))
    arithmetic.write_text(arithmetic.read_text().replace("add out n 4", "add out n 5"))
    changed = observe(src, "separate-edit", (17, 12))
    assert len(changed) == 1 and "vive_compute" not in changed
    manifest.write_text(base)
    assert "vive_compute" in observe(src, "import-again", (17, 12))


def emit_selected_supplier(work):
    provider, app, cache = work/"supplier", work/"choice", work/"choice-cache"
    provider.mkdir()
    app.mkdir()
    (provider/"vive.toml").write_text('[package]\nname="supplier"\nversion="1"\n')
    (provider/"lib.vive").write_text("fn outside() -> out:word = 21\n")
    invoke(provider, cache, "pack", "--no-summaries", "-o", work/"supplier.vpkg")
    (app/"vive.toml").write_text('[package]\nname="choice"\nversion="1"\n'
                                '[dependencies]\nsupplier={artifact="../supplier.vpkg"}\n'
                                '[exports]\nobserved="vive_observed"\n[native]\nlocal=["lib.vive#supplied"]\n')
    source = """method choose<T> in out?:word ok = out err =
private fn local_value() -> out:word = 7
private fn supplied() -> out:word = outside()?
bind choose<i32> local_value
bind choose<word> supplied
private fn through<P>() -> out:word = choose<P>()?
fn observed() -> out:word = through<{ty}>()?
"""
    (app/"lib.vive").write_text(source.format(ty="i32"))
    invoke(app, cache, "emit", "-o", work/"selected")
    (app/"lib.vive").write_text(source.format(ty="word"))
    error = invoke(app, cache, "emit", "-o", work/"selected", success=False)
    assert "cannot emit C for prebuilt worker" in error and "outside" in error, error


def held_callback(work):
    provider, client = work/"callbacks", work/"receipt-client"
    provider.mkdir()
    client.mkdir()
    library = provider/"lib.vive"
    callbacks = (ROOT/"core/bench/static-methods/callbacks.vive").read_text()
    library.write_text(callbacks)
    (provider/"vive.toml").write_text('[package]\nname="callbacks"\nversion="1"\n')
    source = (HERE/"held-callback.vive").read_text()
    for mode, dependency in (("source", 'path="../callbacks"'), ("archive", 'artifact="../callbacks.vpkg"')):
        cache = work/("receipt-" + mode + "-cache")
        if mode == "archive":
            invoke(provider, cache, "pack", "-o", work/"callbacks.vpkg")
            shutil.rmtree(provider)
        (client/"vive.toml").write_text('[package]\nname="receipts"\nversion="1"\n[dependencies]\n'
                                        f'callbacks={{{dependency}}}\n[exports]\nobserved="vive_observed"\n')
        buyer = client/"lib.vive"
        buyer.write_text(source)
        output = work/("receipt-" + mode + ".so")
        invoke(client, cache, "build", "-o", output)
        observed = ctypes.CDLL(str(output)).vive_observed
        word = ctypes.c_uint64
        observed.argtypes = [word, ctypes.POINTER(word)]
        observed.restype = ctypes.c_bool
        value = word()
        assert observed(41, ctypes.byref(value)) and value.value == 48
        if mode == "source":
            library.write_text(callbacks.replace("set word 7\n  return ok", "fault"))
            assert "has no implicit disposer" in invoke(client, cache, "check", success=False)
            library.write_text(callbacks)
        buyer.write_text(source.replace("selected:Fast loan:ref<Fast>", "selected:Risk loan:ref<Risk>"))
        assert "has no implicit disposer" in invoke(client, cache, "check", success=False)


def receiver_methods(work):
    provider, client = work/"policies", work/"receiver-client"
    provider.mkdir()
    client.mkdir()
    shutil.copyfile(ROOT/"core/bench/static-methods/receiver.vive", provider/"lib.vive")
    (provider/"vive.toml").write_text('[package]\nname="policies"\nversion="1"\n')
    shutil.copyfile(HERE/"receiver-client.vive", client/"lib.vive")
    manifest = client/"vive.toml"
    manifest.write_text('[package]\nname="client"\nversion="1"\n[dependencies]\npolicies={path="../policies"}\n'
                        '[exports]\nuse_receiver="vive_use_receiver"\n')

    def observe(output):
        invoke(client, work/"receiver-cache", "build", "-o", output)
        run = ctypes.CDLL(str(output)).vive_use_receiver
        word = ctypes.c_uint64
        run.argtypes = [word, word, ctypes.POINTER(word)]
        run.restype = ctypes.c_bool
        for exact, expected in ((0, 0), (1, 37)):
            result = word(99)
            assert run(37, exact, ctypes.byref(result)) and result.value == expected

    observe(work/"source-receiver.so")
    implementation = provider/"lib.vive"
    original = implementation.read_text()
    implementation.write_text(original.replace("proc discard<U>", "proc discard<U:ord>"))
    api = invoke(provider, work/"receiver-cache", "interface")["contracts"]
    receiver = dict(api["bindings"])["finish"]["methodReceiverBindings"]
    assert receiver[0]["orderParams"] == ["T"], receiver
    assert "discard@" not in json.dumps(api) and "settle@" not in json.dumps(api)
    invoke(provider, work/"receiver-cache", "pack", "-o", work/"ordered.vpkg")
    error = invoke(client, work/"receiver-cache", "check", success=False)
    assert "does not satisfy the order bound" in error, error
    implementation.write_text(original.replace("  drop item", "  locals pending:U\n  move item pending"))
    error = invoke(client, work/"receiver-cache", "check", success=False)
    assert "requires explicit transfer or disposal" in error, error
    implementation.write_text(original)
    invoke(provider, work/"receiver-cache", "pack", "-o", work/"policies.vpkg")
    manifest.write_text(manifest.read_text().replace('path="../policies"', 'artifact="../policies.vpkg"'))
    shutil.rmtree(provider)
    observe(work/"binary-receiver.so")
    archive = work/"policies.vpkg"
    permissive = archive.read_bytes()
    shutil.copyfile(work/"ordered.vpkg", archive)
    error = invoke(client, work/"receiver-cache", "check", success=False)
    assert "does not satisfy the order bound" in error, error
    archive.write_bytes(permissive)

    with (client/"lib.vive").open("a") as source:
        source.write("""
resource Pending id:word
proc unsettle in p:ref<Policy> item:Pending out?:word ok p out err p
  call finish<Policy,Pending> p item out ?
  return ok
end
""")
    error = invoke(client, work/"receiver-cache", "check", success=False)
    assert "has no implicit disposer" in error, error


def programs(work):
    app = work / "programs"
    app.mkdir()
    (app / "vive.toml").write_text("""[package]
name = "example"
version = "1"
[dependencies]
std = {modules = ["ascii"]}
[bin]
answer = "answer"
[test]
decimal = "decimal"
""")
    src = app / "lib.vive"
    src.write_text("""places: word
fn answer() -> status
  ascii_decimal "42" 255 status ?
fn decimal()
  status = answer()?
  guard status == 42
""")

    def command(action, expected=0):
        proc = subprocess.run([ROOT / "vive", action, "--cache", work / "cache"],
                              cwd=app, capture_output=True, text=True)
        assert proc.returncode == expected, proc
        return proc.stdout

    product = Path(json.loads(command("build"))["output"])
    product.unlink()
    command("run", 42)
    command("test")
    src.write_text(src.read_text().replace('"42"', '"43"'))
    command("test", 1)
    command("run", 43)


def platform_programs(work):
    app = work / "platform"
    shutil.copytree(HERE / "platform", app)
    path = work / "two words"
    subprocess.run([ROOT / "vive", "test", app, "--cache", work / "cache", "--", path], check=True)
    assert path.read_bytes() == b"data"


def codecs(work):
    product = invoke(HERE / "codecs", work / "cache", "build", "-o", work / "codec.so")
    native = ctypes.CDLL(product["output"])
    word = ctypes.c_uint64
    view = [ctypes.c_char_p, ctypes.c_size_t]
    out = ctypes.POINTER(word)
    for call, signature in (
        (native.vive_quote, view + view + [word, out]),
        (native.vive_prefix, view * 2 + [out]),
        (native.vive_digest, view + [word, out]),
        (native.vive_translate, view * 3),
        (native.vive_unquote, view + [word] + view + [out, out]),
        (native.vive_number, [word, word] + view + [out]),
        (native.vive_preview, [word, ctypes.c_int64, out, out]),
        (native.vive_decimal_suffix, view + [word, out]),
        (native.vive_hex_suffix, view + [word, out]),
        (native.vive_write, view + view + [word, out]),
        (native.vive_read, view + [word, out, out, out]),
        (native.vive_uleb_prefix, view + [word, word, word, out, out, out]),
        (native.vive_uleb_read, view + [word, out, out]),
        (native.vive_uleb_write, view + [word, word, out]),
    ):
        call.restype, call.argtypes = ctypes.c_bool, signature
    first, size, end = word(), word(), word()
    table = bytes((59 * i + 37) % 256 for i in range(256))
    for n in (0, 15, 16, 31, 32, 63, 64, 65, 256):
        dst = ctypes.create_string_buffer(b"." * (n + 1))
        assert native.vive_translate(table, n, table, len(table), dst, len(dst))
        assert dst.raw[:n+1] == table[:n].translate(table) + b"."
    for table_len, capacity in ((2, 3), (256, 2)):
        dst = ctypes.create_string_buffer(b"...")
        assert not native.vive_translate(b"\1\0\2", 3, table, table_len, dst, capacity)
        assert dst.raw[:3] == bytes([table[1], table[0]]) + b"."
    payload = bytes(range(255))
    assert native.vive_digest(payload, len(payload), 0x1234, first)
    assert first.value == zlib.crc32(payload, 0x1234)
    data = payload * 5
    for pos in (0, 7, 31, 32, 511, 512, 1031, len(data) - 1, len(data)):
        other = data[:pos] + b"\xff" + data[pos:]
        for n in (pos, len(data)):
            assert native.vive_prefix(data, n, other, len(other), first)
            assert first.value == pos
    buf = ctypes.create_string_buffer(256)
    for value in (0, -42, -2**63, 2**63-1, 2**64-1):
        assert native.vive_number(value < 0, value, buf, len(buf), size)
        assert buf.raw[:size.value] == str(value).encode()

    for value in (0, -1234, -2**63, 2**63 - 1):
        label = f"1f:{value}".encode()
        assert native.vive_preview(31, value, first, size)
        assert bool(first.value) == (len(label) <= 8)
        assert size.value.to_bytes(8, "little") == label[:8].ljust(8, b"\0")

    for write, radix in ((native.vive_decimal_suffix, "d"), (native.vive_hex_suffix, "x")):
        for value in (0, 0xabcdef, 2**64 - 1):
            digits = format(value, radix).encode()
            dst = ctypes.create_string_buffer(b"." * 24)
            assert write(dst, 22, value, first)
            assert first.value == 22 - len(digits)
            assert dst.raw[:24] == b"." * first.value + digits + b".."
            short = len(digits) - 1
            assert not write(dst, short, value, first)
            assert dst.raw[:short] == digits[1:]

    for text in ("", '" \\ /', "".join(map(chr, range(32))), "é𝄞水"):
        payload = text.encode()
        assert native.vive_quote(payload, len(payload), buf, len(buf), 2, end)
        assert json.loads(buf.raw[2:end.value]) == text
        token = json.dumps(text).encode()
        assert native.vive_unquote(token, len(token), 0, buf, len(buf), end, size)
        assert end.value == len(token) and buf.raw[:size.value] == payload
    for token in (b'"\\udfff"', b'"\\ud800\\u1040"', b'"\\u123"', b'"\xff"', b'"\0"'):
        assert not native.vive_unquote(token, len(token), 0, buf, len(buf), end, size)

    for payload, prefix in ((b"", b"\0"), (b"a"*128, b"\x80\1")):
        assert native.vive_write(payload, len(payload), buf, len(buf), 1, end)
        assert buf.raw[1:end.value] == prefix + payload
        assert native.vive_read(buf, end.value, 1, first, size, end)
        assert size.value == len(payload) and buf.raw[first.value:end.value] == payload
        assert not native.vive_read(buf, end.value-1, 1, first, size, end)
    assert native.vive_uleb_write(buf, 10, 0, 2**64-1, end) and end.value == 10
    assert native.vive_uleb_read(buf, 10, 0, end, size) and size.value == 2**64-1
    for malformed in (b"\x80\0", b"\x80"*9+b"\2"):
        assert not native.vive_uleb_read(malformed, len(malformed), 0, end, size)
    status = word()
    overflow = b"\x81" + b"\x80" * 8 + b"\x03"
    for raw, bounded, minimal, expected in (
        (b"\x80", 0, 0, (1, 0, 0)),
        (b"\x80" * 10, 0, 0, (2, 0, 0)),
        (overflow, 1, 0, (2, 0, 0)),
        (overflow, 0, 1, (0, 11, 2**63 + 1)),
        (b"\x80\0", 1, 1, (3, 0, 0)),
        (b"\x80\0!", 1, 0, (0, 3, 0)),
    ):
        assert native.vive_uleb_prefix(b"!" + raw, len(raw) + 1, 1, bounded, minimal, status, end, size)
        assert (status.value, end.value, size.value) == expected


def static_bytes(work):
    app, cache = work / "ramp", work / "ramp-cache"
    shutil.copytree(HERE / "data", app)
    source = app / "lib.vive"
    body = source.read_text().removesuffix("  return x + 1\n")
    client = app / "client.c"
    client.write_text("""#include "ramp.h"
int main(void) {
    uint64_t value;
    return sizeof(levels) != 17 || levels[0] != BIAS
        || !vive_last(&value) || value != BIAS + 32
        || !VIVE_INLINE_FN(vive_lookup)(7, &value) || value != BIAS + 14
        || VIVE_INLINE_FN(vive_lookup)(17, &value);
}
""")
    for bias, cc, standard in ((1, "cc", "c11"), (7, "c++", "c++20")):
        source.write_text(body + f"  return x + {bias}\n")
        report = invoke(app, cache, "build", "--kind", "static", "--header", app / "ramp.h")
        assert report["evaluated"] == (["stride", "levels"] if bias == 1 else ["levels"]), report
        if bias == 7:
            assert report["objects"] == ["levels"], report
        subprocess.run([cc, f"-std={standard}", "-O2", "-I", ROOT / "core/runtime", f"-DBIAS={bias}",
                        client, report["output"], "-o", app / "client"], check=True)
        subprocess.run([app / "client"], check=True)
        assert invoke(app, cache, "run", "--entry", "lookup", "--inputs", "7")["result"] == bias + 14
    source.write_text(body + "  guard x < 32\n  return x\n")
    error = invoke(app, cache, "build", success=False)
    assert "data.levels" in error and "refused" in error, error
    source.write_text(body + "  static bytes levels\n  return levels[x]\n")
    assert "cyclic" in invoke(app, cache, "check", success=False)


def pure_function_names(work):
    app = work / "pure"
    app.mkdir()
    (app / "lib.vive").write_text("fn accept x:word\n  guard x < 42\n")
    (app / "vive.toml").write_text('[package]\nname="pure"\nversion="1"\n'
                                   '[[exports]]\nprocedures="accept"\ninline=true\n'
                                   '[native]\nsplit_headers=true\n')
    archive = invoke(app, work/"cache", "build", "--kind", "static")["output"]
    invoke(app, work/"cache", "emit", "-o", app/"units")
    src = app / "read.cc"
    for body in (False, True):
        header = '#include "units/inline/lib.h"\n' if body else ""
        target = "VIVE_INLINE_FN(vive_accept)" if body else "vive_accept"
        src.write_text('#define VIVE_CPP_NAMES\n#define VIVE_CPP_SPANS\n'
                       '#include "units/package-decls.h"\n' + header + f"""
using calls = vive::functions::pure;
static_assert(&calls::accept == &{target});
int main() {{ return !calls::accept(41) || calls::accept(42); }}
""")
        args = ["-I", ROOT/"core/runtime"] if body else [archive]
        subprocess.run(["c++", "-std=c++20", src, *args, "-o", app/"read"], check=True)
        subprocess.run([app/"read"], check=True)


def inline_exports(work):
    sums = work / "sums"
    sums.mkdir()
    (sums / "vive.toml").write_text('[package]\nname="sums"\nversion="1"\n')
    inc = sums / "lib.vive"
    inc.write_text("fn increment(n:word) -> next:word = n +% 1\n")
    app = work / "inline"
    app.mkdir()
    shutil.copy(HERE.parent / "native_assembly/lanes.vive", app)
    manifest = """[package]
name = "ratios"
version = "1"
sources = "lib lanes.vive"
[dependencies]
sums = "../sums"
[[exports]]
procedures = '''
  ratio typed mix lookup
  segment first_byte advance virtual
'''
inline = true
[exports.aliases]
main = "vive_lanes"
ambient_bits = "vive_ambient"
accumulate = "vive_add"
accumulate_at = "vive_add_at"
[[exports]]
prefix = "vive_math_"
procedures = ["scale"]
local = true
[native]
split_headers = true
inline = ["vive_math_scale"]
bound_calls = ["vive_segment"]
"""
    src = app / "lib.vive"
    src.write_text("""places: word
record Counter repr C value:word derive copy forget
record Key repr C align 8 index:range<0,5> derive copy forget
fn segment(parts:slice<bytes>, index) -> value
  let row:bytes
  slice.get row parts index ?
  value = row.u32le[0]
fn advance(x) -> y = increment(x)?
fn virtual(x) -> y = x
fn first_byte(edit dst:mutbytes, parts:slice<bytes>)
  let row:bytes
  slice.get row parts 0 ?
  dst[0] = row[0]
fn lookup(keys:slice<Key>, src:view<Key>, dst:mutview<Key>)
  let key:ref<Key>, item:Key, idx:range<0,5>, i:word
  slice.get key keys 0 ?
  idx = key.index
  int.cast i idx ?
  item = src[i]
  view.write dst 0 item ?
fn accumulate(edit dst:Counter, src:ref<Counter>)
  dst.value = dst.value +% src.value
record Counters repr C rows:array<Counter,2> derive copy forget
fn accumulate_at(edit bank:Counters, index:word, src:ref<Counter>)
  edit.call accumulate bank.rows index src ?
private fn first(src:bytes) -> x = src[0]?
fn mix(edit dst:mutbytes, src:bytes)
  invoke first(src[1,1],x)?
  dst[0] = dst[0] ^ x
record Multiplier factor:word derive copy forget
private fn multiplier x -> result:Multiplier
  result = Multiplier(x)
fn scale(val x) -> y
  m = multiplier(x)?
  y = m.factor *% 3
fn ratio(x, d) -> q, r
  scaled = scale(x)?
  divmod q r scaled d ?
fn typed x y:f32 -> z:f32
  z = x + y
private ambient plus f32.add
fn ambient_bits a b -> bits
  let x y z:f32
  fp.from_bits x a ?
  fp.from_bits y b ?
  z = plus(x, y)?
  return z.bits
""")
    for group, diagnostic in [('procedures = ["main"]', "duplicate exported procedure 'main'"),
                              ('procedures = ["ratio"]\ninlined = true', "unknown option 'inlined'")]:
        (app/"vive.toml").write_text(manifest + "[[exports]]\n" + group)
        assert diagnostic in invoke(app, work/"cache", "build", success=False)
    for grant, missing in (('trust = ["asm:ratios@1/lanes.vive"]', "foreign"),
                           ('[native.trust]\n"ratios@1" = "lib lanes"\n"asm:ratios@2" = "lanes"', "asm")):
        (app/"vive.toml").write_text(manifest + grant + "\n")
        error = invoke(app, work/"cache", "build", success=False)
        assert f"requires --trust-{missing}-module" in error, error
    (app/"vive.toml").write_text(manifest + '[native.trust]\n"ratios@1" = ["lib.vive"]\n"asm:ratios@1" = "lanes"\n')
    consumers = []
    for name, header in (("linked", "package-decls.h"), ("origin", "inline/lib.h"), ("umbrella", "package.h")):
        cc = app / f"{name}.cc"
        target = "vive_math_scale" if name == "linked" else "VIVE_INLINE_FN(vive_math_scale)"
        cc.write_text(f"""#define VIVE_CPP_NAMES
#define VIVE_CPP_SPANS
#define accumulate_at 1
#include "headers/package-decls.h"
#include "headers/{header}"
using calls = vive::functions::ratios;
static_assert(&calls::scale == &{target});
static_assert(&calls::accumulate == vive::entry<&vive::borrowed::vive_add>);
uint64_t {name}(uint64_t x) {{ return *vive::borrowed::get_if<calls::scale>(x); }}
""")
        consumers.append(cc)
    client = app / "client.c"
    client.write_text("""#include "api.h"
#include <fenv.h>
#ifdef __cplusplus
uint64_t linked(uint64_t), origin(uint64_t), umbrella(uint64_t);
template<auto f> uint64_t scaled(uint64_t x) {
    uint64_t y;
    return f(x, &y) ? y : 0;
}
#endif
int main(void) {
    uint64_t q = 42, r = 43;
    uint64_t width, expected = 1;
#if defined(__x86_64__) && !defined(VIVE_DISABLE_ASM)
    if (__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512cd")) expected = 16;
    else if (__builtin_cpu_supports("avx2")) expected = 8;
#endif
    if (!vive_lanes(&width) || width != expected) return 15;
    uint8_t bytes[] = {1, 2, 3, 4};
    vv_bytes parts[] = {{bytes, 4}, {(const uint8_t *)&width, sizeof width}};
    if (vive_segment(parts, 2, 0, &width) || width != expected) return 16;
    if (!vive_segment(parts, 1, 0, &width) || width != 0x04030201) return 17;
    uint8_t result = 0;
    vv_bytes sparse[7] = {{bytes, sizeof bytes}};
    for (size_t i = 1; i < 7; ++i) {
        sparse[i].data = &result;
        sparse[i].len = 1;
        if (vive_first_byte(&result, 1, sparse, 7) || result) return 28;
        sparse[i].len = 0;
    }
    if (!vive_first_byte(&result, 1, sparse, 7) || result != 1) return 29;
#ifdef __cplusplus
    vive::bound_call<&vive_segment> read;
    if (!read.bind(parts, 1, &width)) return 24;
    bytes[0] = 9;
    if (!read(0) || width != 0x04030209 || read(1)) return 25;
    if (read.bind(parts, 2, &width) || read(0)) return 26;
    parts[1] = {nullptr, 0};
    if (!read.bind(parts, 2, &width) || read(1) || !read(0)) return 27;
#endif
    vv_obj_Key key[2], rows[2], dst_key;
    key[0].f0 = 1;
    key[1].f0 = rows[0].f0 = 6;
    rows[1].f0 = 5;
    dst_key.f0 = 0;
    // The slice validates all initialized elements. The raw view validates only reads.
    if (vive_lookup(key, 2, rows, 2, &dst_key, 1) || dst_key.f0 != 0) return 12;
    if (!vive_lookup(key, 1, rows, 2, &dst_key, 1) || dst_key.f0 != 5) return 13;
    key[0].f0 = 0;
    if (vive_lookup(key, 1, rows, 2, &dst_key, 1) || dst_key.f0 != 5) return 14;
    vv_obj_Counter a, b;
    a.f0 = 4;
    b.f0 = 3;
    if (vive_add(&a, &a) || !vive_add(&a, &b) || a.f0 != 7) return 9;
    vv_obj_Counters bank = {0};
    if (!vive_add_at(&bank, 1, &b) || bank.field_rows.data[1].f0 != 3) return 18;
    if (vive_add_at(&bank, 2, &b) || bank.field_rows.data[0].f0 != 0) return 19;
    uint8_t dst = 4, src[] = {0, 5};
    if (vive_mix(src, 1, src, 2) || !vive_mix(&dst, 1, src, 2) || dst != 1) return 10;
    uint64_t next = 9;
    if (vive_advance(UINT64_MAX, &next) != WRAP || next != (WRAP ? 0 : 9)) return 26;
    if (vive_ratio(5, 0, &q, &r) || q != 42 || r != 43) return 1;
    if (!vive_ratio(5, 2, &q, &r) || q != EXPECT || r != 1) return 2;
#ifdef EXTERNAL
    next = 9;
    if ((&vive_advance)(UINT64_MAX, &next) != WRAP || next != (WRAP ? 0 : 9)) return 27;
    if (!(&vive_ratio)(5, 2, &q, &r) || q != EXPECT || r != 1) return 3;
    if (linked(5) != 2 * EXPECT + 1 || origin(5) != linked(5) || umbrella(5) != linked(5)) return 30;
    if (scaled<VIVE_INLINE_FN(vive_math_scale)>(5) != 2 * EXPECT + 1) return 11;
#endif
    volatile uint32_t one = 0x3f800000, half_ulp = 0x33800000;
    uint32_t bits;
    if (!vive_typed(one, half_ulp, &bits) || bits != one) return 4;
    if (fesetround(FE_UPWARD)) return 5;
    if (vive_typed(one, half_ulp, &bits) || bits != one) return 6;
    if (!vive_ambient(one, half_ulp, &q) || q != one + 1) return 7;
    if (vive_ambient(UINT64_MAX, half_ulp, &q) || q != one + 1) return 8;
    return 0;
}
""")
    for factor in (3, 5):
        if factor == 5:
            src.write_text(src.read_text().replace("*% 3", "*% 5"))
            inc.write_text(inc.read_text().replace("+%", "+"))
        archive = invoke(app, work/"cache", "build", "--header", app/"api.h", "--kind", "static")
        invoke(app, work/"cache", "emit", "-o", app/"headers")
        # Rebuild both entry points when increment starts refusing on overflow.
        for cc, options in (("cc", ["-DVIVE_DISABLE_ASM"]), ("c++", ["-std=c++20", "-DEXTERNAL", *consumers, archive["output"]])):
            subprocess.run([cc, "-O2", "-I", ROOT/"core/runtime", f"-DEXPECT={5*factor//2}", f"-DWRAP={int(factor == 3)}",
                            client, *options, "-lm", "-o", app/"client"], check=True)
            subprocess.run([app/"client"], check=True)

    # A cached inline wrapper must not discard edits to a nested resident.
    src.write_text(src.read_text().replace("edit bank:Counters", "bank:Counters"))
    error = invoke(app, work/"cache", "build", success=False)
    assert "edit bank" in error and "val bank" in error, error


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-packages-") as directory:
        programs(Path(directory))
        platform_programs(Path(directory))
        codecs(Path(directory))
        named_products(Path(directory))
        c_entries(Path(directory))
        worker_recovery(Path(directory))
        published_scalar_expression(Path(directory))
        static_bytes(Path(directory))
        pure_function_names(Path(directory))
        inline_exports(Path(directory))
        masked_calls(Path(directory))
        ambient_calls(Path(directory))
        native_services(Path(directory))
        linked_fp_controls(Path(directory))
        prepared_worker_calls(Path(directory))
        typed_tables(Path(directory))
        lane_tables(Path(directory))
        table_domain(Path(directory))
        suite(Path(directory))
        ownership(Path(directory))
        partial_write(Path(directory))
        name_lookup(Path(directory))
        logical_results(Path(directory))
        split_frames(Path(directory))
        host_grants(Path(directory))
        policies(Path(directory))
        shared_banks(Path(directory))
        propagated_effect(Path(directory))
        reordered_records(Path(directory))
        saved_move(Path(directory))
        resident_queue(Path(directory))
        loop_helpers(Path(directory))
        literal_objects(Path(directory))
        transpose_providers(Path(directory))
        helper_objects(Path(directory))
        receiver_methods(Path(directory))
        emit_selected_supplier(Path(directory))
        held_callback(Path(directory))
    print("Package admission, selective imports, shared specialization, incremental builds and opaque native linkage passed.")
