"""Check incremental plans for field transfers, views and stores."""
import ctypes
import subprocess

from check import run
from edit_plans import build, driver, emit, value


def field_locations(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n'
                                     '[exports]\nfirst="vive_first"\nother="vive_other"\n'
                                     '[native]\nlocal=["lib.vive#other"]\n'
                                     '[native.reborrow]\nvive_other=["p"]\n')
    source = work / "lib.vive"
    body = """places: word
fn helper(n) -> y
  return n
pub record Part repr C index:word derive copy forget
pub fn first(n) -> y => helper(n)?
pub fn other(p:ref<Part>) -> x => p.index +% 1
"""
    source.write_text(body)
    emit(work, "warm")
    emit(work, "warm", "--debug-info")
    source.write_text(body.replace("helper(n) -> y\n  return n", "helper(n base) -> y\n  v := n +% base\n  return v")
                      .replace("helper(n)?", "helper(n, 5)?"))
    planned, files = emit(work, "warm")
    assert planned == ["vive_first"] and files == emit(work, "cold")[1]
    assert emit(work, "warm", "--debug-info")[1] == emit(work, "cold", "--debug-info")[1]

    # The helper now needs the bound worker's ordinary source entry.
    source.write_text(source.read_text().replace("  return v", "  return relay(v)?") +
                      "fn relay(n) -> y\n  row := Part(n)\n  return other(&row)?\n")
    lib = work / "linked.so"
    subprocess.check_output([driver, "build", work, "--cache", work / "warm", "-o", lib])
    assert value(ctypes.CDLL(str(lib)), "first", 7) == (True, 13)

    # Restore a retired name after its caller, with a different body.
    source.write_text(body.replace("helper", "prior"))
    emit(work, "warm")
    source.write_text(body.replace("fn helper(n) -> y\n  return n\n", "") +
                      "fn helper(n) -> y => n +% 2\n")
    assert emit(work, "warm", "--debug-info")[1] == emit(work, "fresh", "--debug-info")[1]


def layout_only(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="inline"\nversion="1"\n'
                                    '[exports]\ncharge="vive_charge"\n')
    (work / "lib.vive").write_text("""import "entries.vive" (Entry)
fn stride<T>() -> size:word => sizeof<Entry<T>>()
pub fn charge(n:word) -> total:word => n * stride<slots<u16>>()?
""")
    # Neither the signatures nor the symbolic width of Entry<T> changes.
    # Only the concrete layout gains padding before and after the descriptor.
    for i, (fields, width) in enumerate([("payload:T left right:u8", 40),
                                         ("left:u8 payload:T right:u8", 48)]):
        (work / "entries.vive").write_text(f"pub record Entry<T> {fields}\n")
        build(work, i)
        assert value(ctypes.CDLL(str(work / f"{i}.so")), "charge", 5) == (True, 5 * width)


def projected_fields(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="charges"\nversion="1"\n'
                                    '[[exports]]\nprefix="vive_"\nprocedures=["charge","pick","scan"]\n')
    word = ctypes.c_uint64
    class Store(ctypes.Structure):
        _fields_ = [("first", word * 2), ("others", (word * 2) * 2)]

    source = Store()
    source.first[0], source.others[1][0] = 11, 23
    indices = (word * 3)(0, 1, 2)
    for field in ("first", "others[i]"):
        (work / "lib.vive").write_text(f"""places: word
pub record Item repr C values:word[2] derive copy forget
pub record Store repr C first:Item others:Item[2] derive copy forget
pub fn charge(item:&Item, i):word
  if i == 0 return 7
  return item.values[i - 1] +% i
pub fn pick(source:&Store, i):word => charge(&source.{field}, i)?
pub fn scan(source:&Store, indices:word[]) -> total ! total
  total = 0
  for i in indices
    total +%= pick(source, i)?
""")
        fixed = field == "first"
        plan = build(work, "projected" if fixed else "indexed")
        imports = plan["imported_bodies"]["vive_scan"]
        # scan calls only pick, which in turn calls only charge.
        assert len(imports) == (2 if fixed else 1)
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
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="fields"\nversion="1"\nsources=["box.vive","lib.vive"]\n'
                                    '[dependencies]\nstd={modules=["swap"]}\n'
                                    '[exports]\nfirst="vive_first"\nsecond="vive_second"\nidle="vive_idle"\n')
    (work / "lib.vive").write_text("""import "box.vive" (wrap, read_box)
import std.swap (swap)
pub fn first(x:word) -> y:word
  b := wrap(x)?
  return read_box(&b)?
pub fn second(x:word) -> y:word
  b := wrap(x)?
  next := wrap(x +% 1)?
  swap(edit b, edit next)?
  return read_box(&b)?
pub fn idle(x:word) -> y:word => x +% 2
""")
    # Preserve the signature and effects as the field computation crosses
    # the import budget, then crosses it in the other direction.
    for i, (expr, bias, copied) in enumerate([
        ("box.item", 0, True),
        ("(box.item & 31) +% (box.item >> 5) +% 2", 2, True),
        ("(box.item & 31) +% ((box.item >> 5) & 31) +% 2", 2, False),
        ("box.item +% 3", 3, True),
    ]):
        (work / "box.vive").write_text("pub opaque record Box item:word derive copy forget\n"
                                       "pub fn wrap(x:word) -> box:Box => Box(x)\n"
                                       f"pub fn read_box(box:ref<Box>) -> item:word => {expr}\n")
        plan = build(work, f"transfer{i}")
        lib = ctypes.CDLL(plan["output"])
        for name, result in (("first", 10), ("second", 11)):
            assert value(lib, name, 10) == (True, result + bias)
            assert len(plan["imported_bodies"]["vive_" + name]) == 1 + copied + (name == "second")
        if i:
            assert "vive_idle" not in plan["planned"]


def literal_transfers(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="pairs"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\nsecond="vive_second"\n')
    source = work / "lib.vive"
    header = "pub opaque record Pair lo hi:word derive copy forget\npub fn pair():Pair\n"
    body = """  return .(13 29)
pub fn first(x:word) -> n:word
  p := pair()?
  return x +% p.lo
pub fn second(x:word) -> n:word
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


def separate_view(work):
    """An opaque byte reader's body can change without changing its callers."""
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="views"\nversion="1"\n'
                                    '[exports]\na="vive_a"\nb="vive_b"\n'
                                    '[native]\nseparate=["read.vive"]\n')
    (work / "lib.vive").write_text("""import "read.vive" (byte_test)
places: word
pub fn a(n):word => first(n)?
pub fn b(n):word => first(n)?
pub fn first(n):word
  row:u8[2] := ..0
  return byte_test(row[..n])?
""")
    for i, expr in enumerate(("row[0] +% 1", "row[0] +% 2", "row.len")):
        (work / "read.vive").write_text(f"places: word\npub fn byte_test(row:bytes):word => {expr}\n")
        planned, files = emit(work, "cache")
        if i == 1:
            assert len(planned) == 1
        if i == 2:
            # The reader can no longer refuse. Its callers need the new boundary.
            assert len(planned) > 1
        assert files == emit(work, f"fresh{i}")[1]


def fixed_windows(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="windows"\nversion="1"\n'
                                    '[exports]\nfirst="vive_first"\ntotal="vive_total"\n')
    source = """places: word
pub fn total(n:word, values:view<word>):word
  sum := 0
  for i in ..{limit}
    sum +%= values[i]
  return sum
pub fn first(n):word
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


def resident_transfers(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\nsources=["lib.vive","put.vive"]\n'
                                    '[exports]\nfirst="vive_first"\nfull="vive_full"\n')
    (work / "lib.vive").write_text("""import "put.vive" (push)
static for (name, size) in [(first, 1), (full, 0)]
  pub fn name(x:word) -> result:word
    let rows:buffer<buffer<word>>, row:buffer<word>
    buffer.init rows size ?
    using rows
    buffer.init row x ?
    if try push(edit rows, move row)
      return rows.len
    count := row.capacity
    drop row
    return count
""")
    # The signature, ownership effects and refusal remain the same. Adding
    # a guard must invalidate the primitive used by both previous callers.
    for i, guard in enumerate(("  guard rows.len > 0\n", "", "  guard rows.capacity > 1\n")):
        (work / "put.vive").write_text("pub fn push<T>(edit rows:buffer<T>, take row:T) ! row\n"
                                       + guard + "  buffer.put rows row ?\n")
        plan = build(work, f"push{i}")
        lib = ctypes.CDLL(plan["output"])
        assert value(lib, "first", 7) == (True, 7 if guard else 1)
        assert value(lib, "full", 2) == (True, 2)
        assert bool(plan["imported_bodies"]["vive_first"]) == (not guard)


def store_workers(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="store"\nversion="1"\n'
                                     '[exports]\nuse="vive_use"\n[native]\ninline=["vive_use"]\n')
    src = work / "lib.vive"
    body = """pub fn amount(n:word) -> out:word => n + 1
fn adjust(edit rows:slots<word>, n:word) -> out:word
  slots.reserve rows n ?
  return amount(n)?
pub fn use(edit rows:slots<word>, n:word) -> out:word => adjust(edit rows, n)?
"""
    src.write_text(body)
    emit(work, "warm")
    # Keep the header's import policy after editing a shared callee.
    # Removing the last mutation can move the helper back into the header.
    edited = body.replace("+ 1", "+ 2")
    for i, change in enumerate((edited, edited.replace("slots.reserve rows n ?", "guard n <= rows.len"))):
        src.write_text(change)
        assert emit(work, "warm")[1] == emit(work, f"fresh{i}")[1]


def indexed_edits(work):
    manifest = work / "vive.toml"
    manifest.write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n[exports]\n'
                        'first="vive_first"\nlast="vive_last"\n')
    source = work / "lib.vive"
    row = "pub record Row repr C items:array<word,2> derive copy forget\n"
    shared = """fn increment(edit x:word)
  x +%= 1
pub fn first(edit row:Row)
  edit.call increment row.items 0 ?
pub fn last(edit row:Row)
  edit.call increment row.items 1 ?
"""
    source.write_text(row + shared)
    before = build(work, "initial")
    source.write_text(row + """fn reset(edit x:word)
  x = 0
pub fn clear_first(edit row:Row)
  edit.call reset row.items 0 ?
""" + shared)
    manifest.write_text(manifest.read_text() + 'clear_first="vive_clear_first"\n')
    added = build(work, "added")
    assert set(before["objects"]).isdisjoint(added["objects"]), added


def shared_resident(work):
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="edits"\nversion="1"\n[exports]\nprobe="vive_probe"\n')
    (work / "lib.vive").write_text("""pub record Row repr C rank:word payload:word[4] derive copy forget
fn first(edit rows:buffer<Row>)
  rows[0].rank = 1
pub fn probe(i:word) -> rank:word
  let rows:buffer<Row>
  seed:Row := ..0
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


if __name__ == "__main__":
    run(layout_only)
    run(field_locations)
    run(projected_fields, transparent_transfers)
    run(literal_transfers)
    run(separate_view)
    run(fixed_windows)
    run(resident_transfers)
    run(store_workers)
    run(indexed_edits)
    run(shared_resident)
