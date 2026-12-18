"""Track changes to imported and archived row and record templates."""
import ctypes
import shutil

from check import HERE, invoke, run


def filtered_catalog(tmp):
    """Changing an excluded member also changes the following members' ordinals."""
    book, app, cache = (tmp / name for name in ("lanes", "operations", "lanes-cache"))
    book.mkdir()
    app.mkdir()
    (book / 'vive.toml').write_text('[package]\nlanguage="1"\nname="lanes"\nversion="1"\n')
    manifest = '[package]\nlanguage="1"\nname="operations"\nversion="1"\n[dependencies]\nlanes={path="../lanes"}\n'
    (app / 'lib.vive').write_text("""import lanes (Operation, Lane, Route)
static codes Parts
  static for member in Operation
    static lane := (
Operation::{member}.lane)
    static if lane == Lane::Single
      member
    static else
      static if (lane ==
Lane::Pair)
        (lo_{member}_Pair # )
hi_{member}_Pair)

family PairEnd(name)
  static position := (
Parts::hi_{name}_Pair)
  fn end_{name}():word => position

static for key in Operation
  static if (Operation::{key}.lane ==
    Lane::Pair)
    instantiate PairEnd(key)
  static else
    fn end_{key}():word => 0

pub fn last():word => end_Scale() + end_Move()
pub fn route():word
  static selected := Route::Pair.lane + Route::Single.lane
  return selected
pub fn flags():word
  static selected := Operation::Move.bits + Operation::Copy.bits + Operation::Scale.bits
  return selected
""")
    for mode, expected in (("Hidden", 2), ("Single", 3)):
        (book / 'lib.vive').write_text(f"""pub codes Lane = Hidden Single Pair=9
pub codes Operation columns lane:u8<Lane>={mode} bits:u16<Lane.mask>=0
  Copy Single {mode}
  Move
  Scale Pair Pair
pub codes Route columns lane:u8<Lane>=..
  (Single Pair)
""")
        invoke(book, cache, 'pack', '-o', tmp/'lanes.vpkg')
        for dep in (manifest, manifest.replace('path="../lanes"', 'artifact="../lanes.vpkg"')):
            (app / 'vive.toml').write_text(dep)
            assert invoke(app, cache, 'run', '--entry', 'last') == {'status': 'ok', 'result': expected}
            assert invoke(app, cache, 'run', '--entry', 'route') == {'status': 'ok', 'result': 10}
            bits = 513 if mode == "Hidden" else 514
            assert invoke(app, cache, 'run', '--entry', 'flags') == {'status': 'ok', 'result': bits}
    source = book / 'lib.vive'
    source.write_text(source.read_text().replace('bits:u16', 'bits:u8'))
    invoke(book, cache, 'pack', '-o', tmp/'lanes.vpkg', error="'Lane::Pair.mask' does not fit u8")


def record_templates(tmp):
    # The field list is a dependency even when no Columns value survives lowering.
    api, app, cache = (tmp / name for name in ('schema', 'counter', 'record-cache'))
    api.mkdir()
    app.mkdir()
    rows = api / 'rows.vive'
    (api / 'vive.toml').write_text('[package]\nlanguage="1"\nname="schema"\nversion="1"\nsources=["schema.vive"]\n')
    (api / 'schema.vive').write_text('pub import rows (Columns, CountColumns, word_stride)\n')
    rows.write_text('''pub record Columns<T> first last:T derive copy forget
pub fn word_stride<T>(row:view<T>):bool => row.stride >= 8
pub fragment CountColumns place total syntax order local col position
  static for (col, position) in order
    total += position + 1
''')
    manifest = app / 'vive.toml'
    manifest.write_text('''[package]
language = "1"
name = "counter"
version = "1"
[dependencies]
std = { modules = ["record_fields", "acquire", "bit_indices", "segments", "strided_range", "partition_point", "view_fold"] }
schema = { path = "../schema" }
[exports]
observation = "vive_observe"
boundary = "vive_boundary"
selected = "vive_selected"
pending_from = "vive_pending_from"
bit_window = "vive_bit_window"
compare_samples = "vive_compare_samples"
row_peaks = "vive_row_peaks"
offset_sum = "vive_offset_sum"
row_order = "vive_row_order"
block_samples = "vive_block_samples"
grid_sum = "vive_grid_sum"
fill_cells = "vive_fill_cells"
partial_start = "vive_partial_start"
read_digits = "vive_digits"
edit_rows = "vive_edit_rows"
''')
    shutil.copyfile(HERE / 'record-client.vive', app / 'lib.vive')

    def read():
        return invoke(app, cache, 'run', '--entry', 'observation', '--inputs', '104')['result']

    assert invoke(app, cache, 'run', '--entry', 'compare_samples', '--inputs', '1')['result'] == 1
    assert read() == 3
    rows.write_text(rows.read_text().replace('first last', 'first middle last'))
    assert read() == 6
    invoke(app, cache, 'emit', '-o', tmp / 'units')
    rows.write_text(rows.read_text().replace('position + 1', 'position + 2'))
    assert read() == 9
    edit = invoke(app, cache, 'emit', '-o', tmp / 'units')
    assert edit['planned'] == ['vive_observe'], edit['planned']
    invoke(api, cache, 'pack', '-o', tmp / 'schema.vpkg')
    manifest.write_text(manifest.read_text().replace('path = "../schema"', 'artifact = "../schema.vpkg"'))
    library = tmp / 'record-client.so'
    invoke(app, cache, 'build', '-o', library)
    lib = ctypes.CDLL(str(library))
    word = ctypes.c_uint64

    def scalar(fn, inputs):
        fn.argtypes = [word] * inputs + [ctypes.POINTER(word)]
        fn.restype = ctypes.c_bool
        return fn

    observe = scalar(lib.vive_observe, 1)
    result = word(77)
    assert not observe(99, ctypes.byref(result)) and result.value == 77
    assert observe(104, ctypes.byref(result)) and result.value == 9
    boundary = scalar(lib.vive_boundary, 3)
    end = 2**64 - 1
    for lo, hi in ((0, end), (end - 3, end), (end, end), (end, 0)):
        for key in (0, end - 1, end):
            assert boundary(lo, hi, key, ctypes.byref(result))
            assert result.value == max(lo, min(key, hi))
    selected = scalar(lib.vive_selected, 2)
    mask = (1 << 63) | 2
    assert selected(mask, 2, ctypes.byref(result)) and result.value == 127
    assert not selected(mask, 1, ctypes.byref(result)) and result.value == 127
    assert selected(0, 0, ctypes.byref(result)) and result.value == 0
    offsets = scalar(lib.vive_offset_sum, 1)
    assert offsets(0, ctypes.byref(result)) and result.value == 0
    assert offsets(3, ctypes.byref(result)) and result.value == 20
    assert scalar(lib.vive_row_order, 0)(ctypes.byref(result)) and result.value == 210543
    samples = scalar(lib.vive_block_samples, 4)
    assert samples(11, 2, 8, 2, ctypes.byref(result)) and result.value == 2
    assert samples(end - 4, 2, 8, end, ctypes.byref(result)) and result.value == 3
    assert not samples(11, 0, 8, 0, ctypes.byref(result)) and result.value == 3
    grid = scalar(lib.vive_grid_sum, 3)
    assert grid(3, 0, 3, ctypes.byref(result)) and result.value == 0
    assert grid(3, 3, 1, ctypes.byref(result)) and result.value == 13
    assert grid(3, 3, 3, ctypes.byref(result)) and result.value == 44
    fill = lib.vive_fill_cells
    fill.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, word, ctypes.POINTER(word)]
    fill.restype = ctypes.c_bool
    cells = (ctypes.c_uint8 * 5)(0, 0, 0, 0, 19)
    assert not fill(cells, 4, 2, 5, ctypes.byref(result))
    assert list(cells) == [23, 23, 37, 37, 19]
    assert fill(cells, 4, 2, 3, ctypes.byref(result)) and result.value == 4
    assert list(cells) == [23, 23, 37, 41, 19]
    assert fill(cells, 4, 2, 4, ctypes.byref(result)) and result.value == 4
    assert list(cells) == [23, 23, 37, 37, 19]
    partial = scalar(lib.vive_partial_start, 2)
    assert partial(end, 1 << 63, ctypes.byref(result)) and result.value == 1 << 63
    pending = scalar(lib.vive_pending_from, 2)
    for first in (0, 2, 64):
        assert pending(mask, first, ctypes.byref(result)) and result.value == mask >> first << first
    window = lib.vive_bit_window
    window.argtypes = [word] * 3 + [ctypes.POINTER(word)] * 3
    window.restype = ctypes.c_bool
    outputs = [word() for _ in range(3)]
    for start, limit, expected in ((0, 0, (0, 0, 0)), (0, 2, (2, 0, 1)),
                                   (64, 64, (2, 1 << 63, 0)), (66, 128, (1 << 63, 0, 1))):
        assert window(mask, start, limit, *(ctypes.byref(p) for p in outputs))
        assert tuple(p.value for p in outputs) == expected
    compare = scalar(lib.vive_compare_samples, 1)
    for i, same in enumerate((0, 1, 0, 0)):
        assert compare(i, ctypes.byref(result)) and result.value == same
        assert invoke(app, cache, 'run', '--entry', 'compare_samples', '--inputs', str(i))['result'] == same
    peaks = scalar(lib.vive_row_peaks, 1)
    assert peaks(0, ctypes.byref(result)) and result.value == 10
    assert not peaks(1, ctypes.byref(result)) and result.value == 10
    assert invoke(app, cache, 'run', '--entry', 'row_peaks', '--inputs', '0')['result'] == 10
    digits = scalar(lib.vive_digits, 1)
    assert digits(0, ctypes.byref(result)) and result.value == 2
    assert digits(2, ctypes.byref(result)) and result.value == 248
    assert not digits(3, ctypes.byref(result)) and result.value == 248
    edit = scalar(lib.vive_edit_rows, 1)
    # Failed range opens leave the source intact. A failed call keeps its edits.
    for count, value in enumerate((7, 114, 21, 7)):
        assert edit(count, ctypes.byref(result)) and result.value == value
        assert invoke(app, cache, 'run', '--entry', 'edit_rows', '--inputs', str(count))['result'] == value
    with (app / 'lib.vive').open('a') as source:
        source.write('\nfn float_difference(a b:slice<f32>):bool => different(a,b)\n')
    invoke(app, cache, 'check', error="'f32' is not an integer type")


def literal_row_templates(tmp):
    api, app, cache = (tmp / name for name in ('rules', 'score', 'scores-cache'))
    api.mkdir()
    app.mkdir()
    policy = tmp / 'policy'
    policy.mkdir()
    (policy / "vive.toml").write_text('[package]\nlanguage="1"\nname="policy"\nversion="1"\nsources=["lib.vive"]\n')
    (policy / "lib.vive").write_text("pub family RowPolicy\n  places: word\n")
    table = api / 'rules.vive'
    (api / 'vive.toml').write_text('[package]\nlanguage="1"\nname="rules"\nversion="1"\nsources=["rules.vive"]\n'
                                  '[dependencies]\npolicy={path="../policy"}\n')
    table.write_text('''import policy (RowPolicy)
pub static table `field-factors` =
  left 2
  static for key coefficient in [left 3, right 5]
    (key,
coefficient)
pub static table `row-shape`
  left 7, right 0
pub static table Single
  left 1
pub static table Main
  score `field-factors`
pub static table Extra
  scalar Single
pub static table Groups =
  static for name in [Main, Extra]
    name
instantiate RowPolicy
arithmetic wrapping
places: word
type Width = word
static table Widths
  Width
pub family MeasureRows(name, rows)
  static for T in rows
    fn name(value:T):word => word(value) + sizeof<T>()
pub family Measure(name)
  static for T in Widths
    fn name(value:T):word => word(value) + sizeof<T>()
pub family Sizes(rows)
  static for T in `Widths`
    pub fn sizes():word
      widths:word[1] := [static for U in rows => sizeof<U>()]
      return 10 * sizeof<T>() + widths[0]
pub static table Client
  Width Width
pub family PairSize(name, rows)
  static for L R in rows
    pub fn name():word => 10 * sizeof<L>() + sizeof<R>()
pub family MixedSize(name, Client)
  static for L R in [Width Client]
    pub fn name():word => 10 * sizeof<L>() + sizeof<R>()
pub family Scorer(name, collection, ordinal)
  pub fn name(left) -> result
    right := left + 1
    result = ordinal::{name}
    static for value factor in collection
      result +%= value *% factor
''')
    manifest = app / 'vive.toml'
    manifest.write_text('''[package]
language="1"
name="score"
version="1"
[dependencies]
rules={path="../rules"}
[exports]
score="vive_score"
position="vive_position"
''')
    (app / 'lib.vive').write_text('''import rules as r (Scorer, `row-shape`, Groups, Main, Extra, Single, `field-factors`, Measure, MeasureRows, Sizes, PairSize, MixedSize, Client)
type Width = u8
static table Widths
  Width
instantiate Measure(wide)
instantiate MeasureRows(narrow, Widths)
instantiate Sizes(`Widths`)
instantiate MixedSize(mixed, Width)
instantiate PairSize(qualified, r.Client)
instantiate PairSize(short, Client)
instantiate PairSize(explicit, [Width Width])
pub fn widths():word => wide(200) - narrow(200)
static codes Ordinal
  static for rows in Groups
    static for name _ in rows
      name
static for rows in Groups
  static for name rows in rows
    instantiate Scorer(name, rows, Ordinal)
codes Tail = last=6 endmark=2
record Pair ..`row-shape`:word ..Tail:u8 derive copy forget
pub fn position():word
  p := Pair(10, 20, 3, 4)
  return p.right + p.last
''')

    def score():
        return invoke(app, cache, 'run', '--entry', 'score', '--inputs', '4')['result']

    def position():
        return invoke(app, cache, 'run', '--entry', 'position')['result']

    def widths():
        return [invoke(app, cache, 'run', '--entry', entry)['result']
                for entry in ('widths', 'sizes', 'mixed', 'qualified', 'short', 'explicit')]

    assert widths() == [7, 81, 81, 88, 88, 11]
    assert position() == 23
    table.write_text(table.read_text().replace('left 7, right 0', 'right 0, left 7'))
    assert position() == 13
    assert score() == 45
    table.write_text(table.read_text().replace('left 3', 'right 3'))
    assert score() == 48
    table.write_text(table.read_text().replace('Main, Extra', 'Extra, Main'))
    assert score() == 49
    invoke(api, cache, 'pack', '-o', tmp / 'rules.vpkg')
    manifest.write_text(manifest.read_text().replace('path="../rules"', 'artifact="../rules.vpkg"'))
    assert widths() == [7, 81, 81, 88, 88, 11]
    assert score() == 49 and position() == 13
    maximum = (1 << 64) - 1
    assert int(invoke(app, cache, 'run', '--entry', 'score', '--inputs', str(maximum))['result']) == maximum


if __name__ == "__main__":
    run(filtered_catalog, record_templates, literal_row_templates)
