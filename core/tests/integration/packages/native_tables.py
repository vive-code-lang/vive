"""Link typed tables and prepared worker calls across source and archive boundaries."""
import ctypes
import shutil
import subprocess

from check import ROOT, invoke, run
from scoped_imports import package


def literal_rows(work):
    """A payload keeps its own offsets when only compiled workers remain."""
    book = package(work, "book", """pub table cells u16 offsets starts u8
  3
  7 256
table values u8 offsets cuts u8
  1
  1 1
pub fragment Accumulate syntax source key place dst
  for x y in source.rows[key] values.rows[key]
    dst += x * y
""")
    app = package(work, "reader", """import book (cells as values, Accumulate)
table starts u8
  0 0 0
table rates f32
  1.0
pub fn tagged_rate() -> out:word
  let tag:u8
  value := 255
  u8.from_word tag value ?
  out = rates[0].bits | word(tag)
pub fn total(key:word):word
  sum := 0
  expand Accumulate values key sum
  return sum
""", "book")
    cache = work / "cache"
    assert invoke(app, cache, "run", "--entry", "total", "--inputs", "1")["result"] == 263
    invoke(book, cache, "pack", "--no-summaries", "-o", work / "book.vpkg")
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('book="../book"', 'book={artifact="../book.vpkg"}')
                        + '[exports]\ntotal="vive_total"\ntagged_rate="vive_tagged_rate"\n')
    lib = work / "reader.so"
    invoke(app, work / "cold", "build", "--kind", "shared", "-o", lib)
    image = ctypes.CDLL(str(lib))
    total = image.vive_total
    word = ctypes.c_uint64
    total.argtypes, total.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
    out = word()
    assert total(0, ctypes.byref(out)) and out.value == 3
    assert total(1, ctypes.byref(out)) and out.value == 263
    assert not total(2, ctypes.byref(out)) and out.value == 263
    # Both the byte conversion and the f32 bit import lose their refusal edge after folding.
    tagged = image.vive_tagged_rate
    tagged.argtypes, tagged.restype = [ctypes.POINTER(word)], ctypes.c_bool
    assert tagged(ctypes.byref(out)) and out.value == 0x3F8000FF


def table_domain(work):
    """An edited lookup can begin succeeding beyond the precomputed prefix."""
    project = work / "palette"
    project.mkdir()
    (project / "vive.toml").write_text("""[package]
language = "1"
name = "palette"
version = "1"
sources = ["levels.vive", "colors.vive"]
[[exports]]
prefix = "vive_"
procedures = ["Queries::*", "tint"]
inline = true
""")
    (project / "colors.vive").write_text("""places: word
arithmetic wrapping
pub codes Queries = shade alternate
pub codes Tint columns base:u8
  Start 3
table Tint
  columns step:u8
  2
pub record Swatch repr C bits:word[2] value:u8 derive copy forget
fn palette_row(i):Swatch
  tabulate 2
  bits:word[2] := ..0
  bits[i >> 6] = 1 << (i & 63)
  value := Level::value[i]
  return Swatch(bits, u8(value))
pub fn shade(i):Swatch
  return palette_row(i)
pub fn alternate(i:u8):Swatch
  tabulate 256
  return palette_row(word(i) & 1)
pub fn tint(i):u8
  tabulate 2
  guard i < Level::*.len
  return u8(Tint::base[0] + Tint::step[0] * i)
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
        levels = "pub codes Level columns value:u8\n  Dark 3\n  Light 5\n"
        (project/"levels.vive").write_text(levels + ("  White 7\n" if extra else ""))
        invoke(project, cache, "build", "--kind", "shared", "--profile", "release",
               "--header", work/"palette.h", "-o", library)
        subprocess.run([shutil.which("clang++") or "c++", "-Werror", "-O2", "-std=c++20", "-I", ROOT/"core"/"runtime",
                        client, library, f"-Wl,-rpath,{library.parent}", "-o", exe], check=True)
        subprocess.run([exe, *(["white"] if extra else [])], check=True)


def lane_tables(work):
    project = work / "ranges"
    project.mkdir()
    (project / "vive.toml").write_text("""[package]
language = "1"
name = "ranges"
version = "1"
sources = ["lookup.vive"]
[exports]
convert = "vive_convert"
""")
    # Shrinking the domain makes ordinal 33 succeed through the ordinary
    # provider, followed by refusal at 34 after exactly 31 final stores.
    for step, extent in enumerate((37, 33, 37)):
        (project / "lookup.vive").write_text(f"""places: word
arithmetic wrapping
fn coefficient(key):u8
  tabulate {extent}
  if key == {extent + 1} fail
  return u8(240 / (key + 1))

fn bias edit key
  tabulate u8 32
  guard key < 32
  key = (key ^ 7) & 15

pub fn convert edit dst:mutbytes src:bytes
  for i in ..dst.len
    n := src[i]
    static for shift in [0 1 2]
      y := word(coefficient((n & 31) + 3))
      n = (y + shift) & 31
      bias(edit n)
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
language = "1"
name = "tiles"
version = "1"
sources = ["geometry.vive", "regions.vive"]
[exports]
region = "vive_region"
edge_pair = "vive_edge_pair"
[native]
separate = ["geometry.vive#origin"]
""")
    (project / "regions.vive").write_text("""places: word
arithmetic wrapping
pub record Region repr C point:Point edges:u8[2] first:i64 derive copy forget

fn edge_row(index:word): u8[2]
  tabulate 8
  guard index < 8
  edges:u8[2] := ..0
  edges[0] = u8(index & 7)
  edges[1] = u8(index & 3)
  return edges

pub fn region(index:i32):Region
  tabulate Tile::*.len
  if index == 5 fail
  return Region(origin(index), edge_row(index.bits & 7), i64.min)

pub fn edge_pair(left right column:word):u8
  a := edge_row(left)
  b := edge_row(right)
  b[column] += 8
  return a[column] + b[column]
""")
    class Point(ctypes.Structure):
        _fields_ = [("x", ctypes.c_int16), ("y", ctypes.c_int16)]

    class Region(ctypes.Structure):
        _fields_ = [("point", Point), ("edges", ctypes.c_uint8 * 2), ("first", ctypes.c_int64)]

    geometry = project / "geometry.vive"
    for shift in (8, 4):
        geometry.write_text(f"""places: word
arithmetic wrapping
pub codes Tile = Center Left Right Top Bottom
pub record Point repr C x y:i16 derive copy forget

pub fn origin(index:i32):Point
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
language = "1"
name = "tile_client"
version = "1"
[dependencies]
tiles = {artifact = "../tiles.vpkg"}
[exports]
extract = "vive_extract"
""")
    for field, expected in (("x", -3), ("y", 3)):
        (client / "lib.vive").write_text(f"""import tiles (region)
pub fn extract(index:i32) -> x:i16
  tabulate 4
  tile := region(index)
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
    invoke(project, work/"cache", "build", "--kind", "shared", "-o", lib, error="'region'[5]: initializer refused")


def prepared_worker_calls(work):
    """Repeated calls with overlapping reads, fresh windows and a reentrant host."""
    app, cache = work / "visits", work / "visits-cache"
    app.mkdir()
    (app / "vive.toml").write_text('''[package]
language = "1"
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
    source = '''extern c fn notify(fp:word, index:word) = *fp(_) void
record Counter repr C n:word step:word=1 derive copy forget

fn sample(edit state mask shift offset:Counter, buffer selected:bytes, index step bias scale factor:word)
  x := word(buffer[index])
  guard (x & 1) != 0
  state.n = ((x + bias) * scale + word(selected[0]) * factor) ^ ((mask.n << shift.n) + offset.n)
  mask.n ^= x
  shift.n += shift.step
  offset.n += step * offset.step
  return

fn observe(edit state mask shift offset:Counter, buffer selected:bytes, index step bias scale factor:word) -> value:word
  state.n = 777
  sample(..)
  return state.n

pub fn walk(callback:word, data:bytes, count bias scale factor m s o:word) -> total:word
  sum := 0
  state mask shift offset := Counter(0), Counter(m), Counter(s), Counter(o)
  start := bias + word(data[0])
  for i in 0..count
    if callback != 0
      notify(callback, i)
    if i >= data.len
      sum += 1
      continue
    if try invoke observe(edit state mask shift offset, data, data[i,1], i, i+1, start, scale, factor, value)
      sum = sum + value
      drop value
    else
      sum = sum + 1
  return sum

pub fn first(data:bytes) -> value:word
  state mask shift offset := Counter(0), Counter(4), Counter(5), Counter(6)
  return observe(edit state mask shift offset, data, data, 0, 1, 1 + word(data[0]), 2, 3)
'''
    variant = source.replace("scale, factor,", "scale + i, factor + i,")
    again = "pub fn again(" + variant.split("pub fn walk(", 1)[1].split("pub fn first(", 1)[0]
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


if __name__ == "__main__":
    run(prepared_worker_calls, typed_tables, lane_tables, table_domain, literal_rows)
