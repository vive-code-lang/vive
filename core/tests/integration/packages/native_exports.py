"""Call public C and C++ APIs, including inline exports and named products."""
import ctypes
import shutil
import subprocess

from check import HERE, ROOT, invoke, run
from scoped_imports import package


def named_products(work):
    """The declaring package owns each C spelling, including inside a qualified product."""
    provider, client = work/"planes", work/"shelf"
    provider.mkdir()
    client.mkdir()
    manifest = '[package]\nlanguage="1"\nname="planes"\nversion="1"\n[exports]\ndimensions="vive_dimensions"\n'
    (provider/"lib.vive").write_text("""places: word
arithmetic wrapping
pub record Plane repr C width:u8 signed field_signed f0 UINT64_MAX derive copy forget
pub record Palette repr C rows:Plane[2] derive copy forget
pub record Scale repr C kind:u8 factor:f32 derive copy forget
pub codes Plane c = Tall=13 Wide
pub codes Width c = Largest=0xffffffffffffffff
pub codes Axis c = Right Left
pub codes Access c = public
pub fn dimensions(seed:word):Palette
  tabulate 16
  plane := Plane(u8(seed), 7, 3, 11, 99)
  let rows:Plane[2]
  array.fill rows plane
  return Palette(rows)
""")
    (client/"lib.vive").write_text("""pub import planes (Palette, Plane, Scale, Width, dimensions)
places: word
arithmetic wrapping
pub record Shelf repr C palette:Palette scale:Scale _t:f64 derive copy forget
pub fn shelf(seed:word):Shelf
  return Shelf(dimensions(seed), Scale(3, 1.0), 0.0)
pub fn labels shelf:Shelf -> sum
  plane := shelf.palette.rows[1]
  return word(plane.width) + plane.signed + plane.field_signed + plane.f0
pub fn install(edit data:mutbytes, seed)
  let output:mutview<Palette>
  view.open output data 0 1 ?
  palette := dimensions(seed)
  view.write output 0 palette ?
""")
    config = '[package]\nlanguage="1"\nname="shelf"\nversion="1"\n[exports]\nshelf="vive_shelf"\nlabels="vive_labels"\ninstall="vive_install"\n'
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
  if (!vive_shelf(13, &shelf) || shelf.field_0x5fx74 != 0) return 1;
  memset(&shelf.field_palette, 0xAB, sizeof(shelf.field_palette));
  if (!vive_install((uint8_t *)&shelf.field_palette, sizeof(shelf.field_palette), 13)) return 2;
  for (size_t i = 0; i < 2; ++i) {
    vv_obj_Plane *item = &shelf.field_palette.rows.data[i];
    for (size_t j = sizeof(item->width); j < offsetof(vv_obj_Plane, field_signed); ++j)
      if (((unsigned char *)item)[j] != 0xAB) return 3;
  }
  vv_obj_Plane *p = &shelf.field_palette.rows.data[1];
  if (p->width != 13 || p->field_signed != 7 || p->field_field_signed != 3 ||
      p->field_f0 != 11 || p->field_UINT64_MAX != 99) return 4;
#if defined(__cplusplus) && __cplusplus >= 202002L
  namespace v = vive::borrowed;
  auto &[colors, units, clock_bits] = shelf;
  units.factor = 0x7f800123;
  static_assert(!std::is_invocable_v<decltype(v::values), vv_obj_Palette>);
  auto scale = v::values(shelf.field_scale);
  static_assert(std::is_same_v<decltype(scale.factor), float>);
  if (std::bit_cast<uint32_t>(scale.factor) != shelf.field_scale.factor || v::bits(scale).kind != 3) return 5;
  auto saved = v::bits<vv_obj_Shelf>({colors, units, -0.0});
  auto [palette, raw, stamp] = v::values(saved);
  if (raw.factor != shelf.field_scale.factor || std::bit_cast<uint64_t>(stamp) != (uint64_t{1} << 63)) return 6;
#endif
  p->field_field_signed = 17;
  uint64_t sum;
  return !vive_labels(shelf, &sum) || sum != 48;
}
""")
            subprocess.run([cc, "-std="+standard, "-I", ROOT/"core/runtime", src, lib, "-o", work/"read"], check=True)
            subprocess.run([work/"read"], check=True)


def c_entries(work):
    """Exercise public C and Vive entries alongside a private thread-local disposer."""
    from concurrent.futures import ThreadPoolExecutor

    project = work / "entries"
    project.mkdir()
    (project / "lib.vive").write_text("""pub fn advance(pc base step:word):word
  guard pc != 0 && step != 0
  return base + step
pub fn echo(x:i32):i32 => x
pub extern c threadsafe noescape fn thread_swap(next:word) -> previous:word = cursor thread_local
pub extern c threadsafe noescape fn global_swap(next:word) -> previous:word = cursor global
opaque mobile record Ticket dispose via put value:word
fn put(value:word)
  old := thread_swap(value)
pub fn remember(x limit:word)
  if x >= limit
    return
  using ticket := Ticket(x)
""")
    source = project / "vive.toml"
    spec = """[package]
language="1"
name="entries"
version="1"
[exports]
advance="vive_checked_advance"
echo="vive__cleanup_echo"
thread_swap="vive_thread_swap"
global_swap="vive_global_swap"
remember="vive_remember"
[native]
trust=["entries@1/lib.vive"]
[native.c_abi]
swap_here="vive_thread_swap(uint64_t) -> uint64_t"
swap_image="vive_global_swap(uint64_t) -> uint64_t"
offset="vive_checked_advance(caller, void*, size_t) -> void*"
vive__cleanup_relay="vive__cleanup_echo(int) -> int"
"""
    source.write_text(spec)
    client = project / "main.c"
    client.write_text("""#include "client.h"
int main(void) {
  char data[4];
  if (!vive_remember(7, 7) || swap_here(0)) return 1;
  if (!vive_remember(7, 8) || swap_here(0) != 7) return 1;
  return offset(data, 2) != data + 2 || offset(data, 0) || vive__cleanup_relay(-8) != -8;
}
""")
    cache = project / "cache"
    lib, exe = project / "client.a", project / "client"
    options = ("--kind", "static", "--header", project / "client.h", "-o", lib)
    invoke(project, cache, "build", *options)
    subprocess.run(["cc", client, lib, "-o", exe], check=True)
    subprocess.run([exe], check=True)
    source.write_text(spec.replace("vive__cleanup_relay=", "renamed="))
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
    assert loaded.renamed(-9) == -9 and not hasattr(loaded, "vive__cleanup_relay")
    source.write_text(spec.replace("void*, size_t", "void*, unsigned"))
    invoke(project, cache, "build", *options, error="vive_checked_advance")
    source.write_text(spec)
    code.write_text(code.read_text().replace("global_swap(next:word)", "global_swap(edit next:word)"))
    invoke(project, cache, "interface", error="one word by value")


def static_bytes(work):
    app, cache = work / "ramp", work / "ramp-cache"
    shutil.copytree(HERE / "data", app)
    source = app / "lib.vive"
    # Give adjust its own native object and prevent inlining.
    # A retained body would conflict before the table bytes are compared.
    body = source.read_text().replace("fn adjust(", "pub fn adjust cold(").removesuffix("  return x + 1\n")
    reader = package(work, "reader", "pub import ramp (lookup)\n")
    with (reader / "vive.toml").open("a") as manifest:
        manifest.write('ramp={artifact="../ramp.vpkg"}\n')
    joint = package(work, "joint", "pub import reader (lookup)\n")
    with (joint / "vive.toml").open("a") as manifest:
        manifest.write('reader={artifact="../reader.vpkg"}\nsupplier={package="ramp",path="../ramp"}\n')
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
        invoke(app, cache, "pack", "--body", "lookup", "-o", work / "ramp.vpkg")
        # The packed reader carries the same tables as the source supplier.
        if bias == 7:
            invoke(joint, cache, "check", error="data.levels: conflicting bytes")
        invoke(reader, cache, "pack", "-o", work / "reader.vpkg")
        for project in (app, reader, joint):
            assert invoke(project, cache, "run", "--entry", "lookup", "--inputs", "7")["result"] == bias + 14
    (reader / "lib.vive").write_text("pub fn seed(edit dst:mutbytes)\n  dst[0] = 2\n")
    with (reader / "vive.toml").open("a") as manifest:
        manifest.write('[data]\nstride={size=1,init="seed"}\n')
    invoke(reader, cache, "check", error="duplicate data symbol 'stride'")
    source.write_text(body + "  guard x < 32\n  return x\n")
    error = invoke(app, cache, "build", error="data.levels")
    assert "refused" in error, error
    source.write_text(body + "  static bytes levels\n  return levels[x]\n")
    invoke(app, cache, "check", error="cyclic")


def pure_function_names(work):
    app = work / "pure"
    app.mkdir()
    (app / "lib.vive").write_text("pub fn VV_CPP_FUNCTION x:word\n  guard x < 42\n")
    (app / "vive.toml").write_text('[package]\nlanguage="1"\nname="pure"\nversion="1"\n'
                                   '[[exports]]\nprocedures="VV_CPP_FUNCTION"\ninline=true\n'
                                   '[native]\nsplit_headers=true\n')
    archive = invoke(app, work/"cache", "build", "--kind", "static")["output"]
    invoke(app, work/"cache", "emit", "-o", app/"units")
    src = app / "read.cc"
    for body in (False, True):
        header = '#include "units/inline/lib.h"\n' if body else ""
        target = "VIVE_INLINE_FN(vive_VV_CPP_FUNCTION)" if body else "vive_VV_CPP_FUNCTION"
        src.write_text('#define VIVE_CPP_NAMES\n#define VIVE_CPP_SPANS\n'
                       '#include "units/package-decls.h"\n' + header + f"""
using calls = vive::functions::pure;
static_assert(&calls::VV_CPP_FUNCTION == &{target});
int main() {{ return !calls::VV_CPP_FUNCTION(41) || calls::VV_CPP_FUNCTION(42); }}
""")
        args = ["-I", ROOT/"core/runtime"] if body else [archive]
        subprocess.run(["c++", "-std=c++20", src, *args, "-o", app/"read"], check=True)
        subprocess.run([app/"read"], check=True)


def inline_exports(work):
    sums = work / "sums"
    sums.mkdir()
    (sums / "vive.toml").write_text('[package]\nlanguage="1"\nname="sums"\nversion="1"\n')
    inc = sums / "lib.vive"
    inc.write_text("pub fn increment(n:word) -> next:word => n +% 1\n")
    app = work / "inline"
    app.mkdir()
    shutil.copy(HERE.parent / "native_assembly/lanes.vive", app)
    manifest = """[package]
language = "1"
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
    src.write_text("""import sums (increment)
places: word
pub record Counter repr C value:word derive copy forget
pub record Key repr C align 8 index:range<0,5> derive copy forget
pub fn segment(parts:bytes[], index) -> value
  let row:bytes
  slice.get row parts index ?
  value = row.u32le[0]
pub fn advance(x) -> y => increment(x)
pub fn virtual(x) -> y => x
pub fn first_byte(edit dst:mutbytes, parts:bytes[])
  let row:bytes
  slice.get row parts 0 ?
  dst[0] = row[0]
pub fn lookup(keys:Key[], src:view<Key>, dst:mutview<Key>)
  let key:&Key, item:Key, idx:range<0,5>, i:word
  slice.get key keys 0 ?
  idx = key.index
  int.cast i idx ?
  item = src[i]
  view.write dst 0 item ?
pub fn accumulate(edit dst:Counter, src:&Counter)
  dst.value = dst.value +% src.value
pub record Counters repr C rows:Counter[2] derive copy forget
pub fn accumulate_at(edit bank:Counters, index:word, src:&Counter)
  edit.call accumulate bank.rows index src ?
fn first(src:bytes) -> x => src[0]
pub fn mix(edit dst:mutbytes, src:bytes)
  invoke first(src[1,1],x)?
  dst[0] = dst[0] ^ x
pub record Multiplier factor:word derive copy forget
fn multiplier x -> result:Multiplier
  result = Multiplier(x)
pub fn scale(val x) -> y
  m := multiplier(x)
  y = m.factor *% 3
pub fn ratio(x, d) -> q, r
  scaled := scale(x)
  divmod q r scaled d ?
pub fn typed x y:f32 -> z:f32
  z = x + y
ambient fn plus = f32.add
pub fn ambient_bits a b -> bits
  let x y z:f32
  fp.from_bits x a ?
  fp.from_bits y b ?
  z = plus(x, y)
  return z.bits
""")
    for group, diagnostic in [('procedures = ["main"]', "duplicate exported procedure 'main'"),
                              ('procedures = ["ratio"]\ninlined = true', "unknown option 'inlined'")]:
        (app/"vive.toml").write_text(manifest + "[[exports]]\n" + group)
        invoke(app, work/"cache", "build", error=diagnostic)
    for grant, missing in (('trust = ["asm:ratios@1/lanes.vive"]', "foreign"),
                           ('[native.trust]\n"ratios@1" = "lib lanes"\n"asm:ratios@2" = "lanes"', "asm")):
        (app/"vive.toml").write_text(manifest + grant + "\n")
        invoke(app, work/"cache", "build", error=f"requires --trust-{missing}-module")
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
    // NarrowLane(4) starts at 8 and expands IncludeBits(4).
    else if (__builtin_cpu_supports("avx2")) expected = 12;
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
    key[0].field_index = 1;
    key[1].field_index = rows[0].field_index = 6;
    rows[1].field_index = 5;
    dst_key.field_index = 0;
    // The slice validates all initialized elements. The raw view validates only reads.
    if (vive_lookup(key, 2, rows, 2, &dst_key, 1) || dst_key.field_index != 0) return 12;
    if (!vive_lookup(key, 1, rows, 2, &dst_key, 1) || dst_key.field_index != 5) return 13;
    key[0].field_index = 0;
    if (vive_lookup(key, 1, rows, 2, &dst_key, 1) || dst_key.field_index != 5) return 14;
    vv_obj_Counter a, b;
    a.field_value = 4;
    b.field_value = 3;
    if (vive_add(&a, &a) || !vive_add(&a, &b) || a.field_value != 7) return 9;
    vv_obj_Counters bank = {0};
    if (!vive_add_at(&bank, 1, &b) || bank.field_rows.data[1].field_value != 3) return 18;
    if (vive_add_at(&bank, 2, &b) || bank.field_rows.data[0].field_value != 0) return 19;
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
        clients = [("cc", ["-DVIVE_DISABLE_ASM"]), ("c++", ["-std=c++20", "-DEXTERNAL", *consumers, archive["output"]])]
        if factor == 3:
            # Exercise the narrow constant-writing variant even on AVX-512 hosts.
            clients.append(("cc", ['-D__builtin_cpu_supports(f)=!__builtin_strcmp(f,"avx2")']))
        for cc, options in clients:
            subprocess.run([cc, "-O2", "-I", ROOT/"core/runtime", f"-DEXPECT={5*factor//2}", f"-DWRAP={int(factor == 3)}",
                            client, *options, "-lm", "-o", app/"client"], check=True)
            subprocess.run([app/"client"], check=True)

    # A cached inline wrapper must not discard edits to a nested resident.
    src.write_text(src.read_text().replace("edit bank:Counters", "bank:Counters"))
    error = invoke(app, work/"cache", "build", error="edit bank")
    assert "val bank" in error, error


if __name__ == "__main__":
    run(named_products, c_entries, static_bytes, pure_function_names, inline_exports)
