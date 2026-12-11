"""Exercise both languages at the same package and object boundaries."""
import ctypes
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
FIXTURE = Path(__file__).with_name('mixed')
CASES = [(b'',0,0),(bytes.fromhex('00000000'),0,0),(bytes.fromhex('01000000'),0,1),
         (bytes.fromhex('00000001ff'),1,1),(b'abcd',1,0),(b'abcd',(1<<64)-1,0)]


def command(action, pkg, cache, *flags, error=None):
    run = subprocess.run([ROOT/'vive','package',action,pkg,'--cache',cache,*flags],capture_output=True,text=True)
    if error is not None:
        if run.returncode != 1 or error not in run.stderr:
            raise AssertionError((run.returncode,run.stderr,run.stdout))
        return
    if run.returncode:
        raise RuntimeError(run.stderr)
    return json.loads(run.stdout)


def native(library, symbol, cases):
    fn = getattr(ctypes.CDLL(str(library)),symbol)
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,ctypes.c_uint64,ctypes.POINTER(ctypes.c_uint64)]
    fn.restype = ctypes.c_bool
    for data,index,expected in cases:
        result = ctypes.c_uint64(99)
        assert fn(data,len(data),index,ctypes.byref(result)) and result.value == expected, (data,index,result.value)


def renamed_edit(tmp):
    """The edited slot follows both carriers of a product and changes only on refusal."""
    p = tmp/'renamed'
    p.mkdir()
    (p/'vive.toml').write_text('''[package]
name = "cursor"
version = "1"
[[module]]
name = "cursor"
interface = "interface.vive"
core = ["step.vive"]
[exports]
"cursor.step" = "vive_step"
''')
    (p/'interface.vive').write_text('''module cursor;
pub domain W = 0..18446744073709551615;
pub record Pair { left: W; right: W; }
pub sum Outcome { Hit(W), Miss }
pub step(pair:Pair, edit offset:W) -> Outcome
    exits ok(old) = Hit(old), err() = Miss;
''')
    (p/'step.vive').write_text('''implements step in a b pos old?
  eq a b else miss
  set old pos
  return ok
miss:
  add pos pos 1
  return err
end
''')
    command('build', p, tmp/'cache', '-o', tmp/'cursor.so', error="edit input 'pos'")


def framed_calls(tmp):
    """Cross a real file import on both exits, including caller-visible retained words."""
    source = tmp/'ops.vive'
    source.write_text('module math; domain Digit=0..9; '
                      'pub identity(x:Digit)->Digit { return x; } '
                      'pub checked(x:Digit)->Digit { return identity(x); }')
    (tmp/'words.vive').write_text('''import ops.vive
proc mix in x:word mask:word ok = err =
surface -> x {
  if mask == 0 { return; }
  return (x +% 1) & mask;
}
end
proc from_core in n:word mask:word result?:word ok = result err =
  locals digit:word
  call mix n mask -> used refused
used:
  call checked n result ?
  return ok
refused:
  set result n
  return ok
end
''')
    bin = ROOT/'core/.lake/build/bin/vive'
    def run(x, mask):
        result = subprocess.check_output([bin,'run',tmp/'words.vive','from_core',str(x),str(mask)],text=True)
        return json.loads(result)
    assert run((1<<64)-1, 7) == {'status':'ok','result':0}
    assert run(22, 0) == {'status':'ok','result':22}
    assert run(18, 255) == {'status':'err','result':None}
    # The physical body in this scalar module is parsed before m is bound.
    # The expression supplies a detached word to the mutating physical worker.
    domain = 'pub domain Word = 0 .. 18446744073709551615; '
    source.write_text('module ops; ' + domain +
                      'pub proc adjust(x:word, out?:word) ok(=,out) err(=) { x = x +% 1; return ok(out = x); }')
    entry = tmp/'entry.vive'
    entry.write_text('module entry; import ops as m; ' + domain +
                     'pub proc score(val x:word, out?:word) ok(=,out) err(=) { return ok(out = m.adjust(x) +% x); }')
    result = subprocess.check_output([bin, 'run', entry, 'score', '7'], text=True)
    assert json.loads(result) == {'status':'ok','result':15}
    source.write_text('module math; domain Digit=0..9; pub f(x:Digit)->Digit { return x +% 1; }')
    bad=subprocess.run([bin,'check',source],text=True,capture_output=True)
    assert bad.returncode and 'requires an unsigned full-word domain' in bad.stderr, bad
    module=tmp/'names.vive'
    module.write_text('proc names in v3:word _v3:word out?:word ok = out err =\n'
                      'surface {\n  total := v3 +% _v3; return total & v3;\n}\nend\n')
    result=subprocess.check_output([bin,'run',module,'names','7','3'],text=True)
    assert json.loads(result)=={'status':'ok','result':2}
    module.write_text('proc observe in x:word result?:word ok = result err =\n'
                      'surface {\n  return twice(x, 7) +% x;\n}\nend\n'
                      'private proc twice in x:word minimum:word result?:word ok = result err =\n'
                      '  le minimum x ?\n  add x x x\n  set result x\n  return ok\nend\n')
    for x,expected in [(3,{'status':'err','result':None}),(9,{'status':'ok','result':27})]:
        result=subprocess.check_output([bin,'run',module,'observe',str(x)],text=True)
        assert json.loads(result)==expected


def framed_call_graph(tmp):
    """Recursion can cross separately lowered body groups."""
    path = tmp/'chain.vive'
    def definition(i, target):
        return (f'proc f{i} in val x:word out?:word ok = out err =\n'
                f'surface {{\n  return {target};\n}}\nend\n')
    bodies = [definition(i, f'f{i+1}(x)') for i in range(6)]
    path.write_text(''.join(bodies) + definition(6, 'x'))
    compiler = ROOT/'core/.lake/build/bin/vive'
    result = subprocess.check_output([compiler,'run',path,'f0','42'], text=True)
    assert json.loads(result) == {'status':'ok','result':42}
    terminal = definition(6, 'f0(x - 1) + 2').replace('  return', '  if x == 0 { return 0; } return')
    path.write_text(''.join(bodies) + terminal)
    result = subprocess.check_output([compiler,'run',path,'f0','3'], text=True)
    assert json.loads(result) == {'status':'ok','result':6}


def package_recursion(tmp):
    project = tmp / 'recursive'
    project.mkdir()
    (project / 'vive.toml').write_text("""[package]
name="counts"
version="1"
[[module]]
name="count"
interface="interface.vive"
core=["step.vive"]
surface=["count.vive"]
[exports]
"count.countdown"="vive_count"
""")
    (project / 'interface.vive').write_text(
        'module count; pub domain Word=0..18446744073709551615; step(n:Word)->Word; pub countdown(n:Word)->Word;')
    (project / 'step.vive').write_text('implements step in n result?\n  call countdown n result ?\n  return ok\nend\n')
    (project / 'count.vive').write_text(
        'module count; implements countdown(n) { if n == 0 { return 0; } return step(n - 1) + 2; }')
    cache = tmp / 'count-cache'
    assert command('run', project, cache, '--entry', 'count.countdown', '--inputs', '13') == {
        'status': 'ok', 'result': 26}
    library = tmp / 'counts.so'
    command('build', project, cache, '-o', library)
    fn = ctypes.CDLL(str(library)).vive_count
    word = ctypes.c_uint64
    fn.argtypes = [word, ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    result = word(0)
    assert fn(13, ctypes.byref(result)) and result.value == 26


def signed_view(tmp):
    source = tmp / 'signed.vive'
    source.write_text('module signed; domain Offset = -128..127; '
                      'pub shift(view bytes:Bytes, n:Offset)->Offset { return Offset(bytes[0]) + n; }')
    unit, code, library = (tmp / name for name in ('shift.vive', 'shift.c', 'shift.so'))
    subprocess.run([ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'shift',
                    '--calls', 'auto', '--output', unit], check=True)
    code.write_bytes(subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC', 'export', unit, 'surface_export', 'vive_shift']))
    subprocess.run(['clang', '-O2', '-shared', '-fPIC', '-I', ROOT/'core/runtime', code, '-o', library], check=True)
    shift = ctypes.CDLL(str(library)).vive_shift
    word = ctypes.c_int64
    shift.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, ctypes.POINTER(word)]
    shift.restype = ctypes.c_bool
    for data, n, answer in [(b'a', -100, -3), (b'a', 32, None), (b'', 0, None)]:
        result = word(910)
        ok = shift(data, len(data), n, ctypes.byref(result))
        assert (ok, result.value) == (answer is not None, 910 if answer is None else answer)


def package_spawn_permission(tmp):
    """Recheck a parallel worker when its shared interface drops spawn permission."""
    project = tmp / 'parallel'
    project.mkdir()
    (project / 'vive.toml').write_text('[package]\nname="parallel"\nversion="1"\n'
        '[[module]]\nname="workers"\ninterface="api.vive"\ncore=["body.vive"]\n')
    interface = project / 'api.vive'
    interface.write_text('module workers; pub domain W = 0..18446744073709551615; pub run(x:W) -> W !{spawn};')
    (project / 'body.vive').write_text(
        'proc idle in - ok - err -\n  return ok\nend\n'
        'implements run in x y?\n  parallel idle | idle -> done done done done done\n'
        'done:\n  set y x\n  return ok\nend\n')
    cache = tmp / 'parallel-cache'
    command('check', project, cache)
    interface.write_text(interface.read_text().replace(' !{spawn}', ''))
    command('check', project, cache, error='requires a spawn effect')


def package_framed_peer(tmp):
    """Resolve a framed call in its local module before assigning package link names."""
    project = tmp / 'physical'
    project.mkdir()
    (project / 'vive.toml').write_text('[package]\nname="physical"\nversion="1"\n'
        '[[module]]\nname="math"\ncore=["math.vive"]\n[exports]\n"math.inc"="vive_inc"\n')
    (project / 'math.vive').write_text(
        'proc identity in val x:word result?:word ok = result err =\n'
        '  set result x\n  return ok\nend\n'
        'proc inc in val x:word result?:word ok = result err =\n'
        '  surface {\n    return identity(x) + 1;\n  }\nend\n')
    assert command('run',project,tmp/'physical-cache','--entry','math.inc','--inputs','41') == {
        'status':'ok','result':42}


def package_generated_peer(tmp):
    project = tmp / 'generated'
    project.mkdir()
    (project/'vive.toml').write_text('[package]\nname="neighbors"\nversion="1"\n'
        '[[module]]\nname="math"\ncore=["ops.vive"]\n'
        '[[module]]\nname="user"\ncore=["user.vive"]\n[exports]\n"user.score"="vive_score"\n')
    provider = project/'family.vive'
    provider.write_text("""arithmetic wrapping
static table Offsets
  left delta, right 7
family Pair(name, step)
  places: word
  fn {name}_pair(?second, x, ?first) -> first second
    first = x
    second = x + step
family Series(prefix, offsets=[(first, 7)], delta=4)
  places: word
  static for pos delta in offsets
    fn {prefix}_{pos} x => x + delta
  fn {prefix}_base x => x + delta
""")
    (project/'ops.vive').write_text("""import family.vive
namespace lane
static for side delta in [next 1, skip 2]
  /*
  instantiate Hidden()
  */
  static for pos step in Offsets
    instantiate Pair({side}_{pos}, step)
  instantiate Series(side, Offsets, delta)
instantiate Series(fixed)
""")
    user = project/'user.vive'
    user.write_text("""import math as m
calls m.lane_next: left_pair left
codes Keyword
import math
implements
end
places: word
fn score(x) -> out
  /*
implements score in x out?
  */
  implements := Keyword::implements
  guard implements == 2
  a, b = left_pair(x)?
  first, second = m.lane_skip_left_pair(18446744073709551615)?
  guard left(x)? == b
  guard m.lane_skip_left(18446744073709551615)? == second
  guard m.lane_fixed_first(0)? == 7, m.lane_fixed_base(0)? == 4
  guard second == 1
  out = 10 *% a +% b
""")
    def score():
        return command('run', project, tmp/'neighbors-cache', '--entry', 'user.score', '--inputs', '3')

    assert score() == {'status': 'ok', 'result': 34}
    original = provider.read_text()
    provider.write_text(original.replace('left delta', 'left 2'))
    assert score() == {'status': 'ok', 'result': 35}
    provider.write_text(original)
    user.write_text(user.read_text().replace('calls m.lane_next:', 'calls m.lane_skip:'))
    assert score() == {'status': 'ok', 'result': 35}


def native_returns(tmp):
    """Call named and runtime providers through linked and inline entries."""
    project = shutil.copytree(FIXTURE.with_name('header'), tmp/'header')
    cache, lib = tmp/'headers-cache', project/'lib.vive'
    command('build', project, cache, '--kind', 'static', '--header', tmp/'exports.h', '-o', tmp/'keys.a')
    for cc in ['cc', 'c++']:
        subprocess.run([cc, '-O2', '-I', ROOT/'core/runtime', '-I', project, '-I', tmp,
                        project/'client.c', tmp/'keys.a', '-o', tmp/'keys'], check=True)
        subprocess.run([tmp/'keys'], check=True)
    original = lib.read_text()
    lib.write_text(original.replace('.code(const Key*) value', '.code value'))
    command('check', project, cache, error='requires one typed pointer')
    lib.write_text(original.replace('noescape selected', 'selected'))
    command('check', project, cache, error='retained noescape word input')
    lib.write_text(original.replace('written used:word', 'written used:i32'))
    command('check', project, cache, error='C length result requires a word')
    lib.write_text(original.replace('const char*', 'char*', 1))
    command('check', project, cache, error='incompatible C pointer hint')
    lib.write_text(original.replace('*fp(', '*key_at(', 1))
    command('check', project, cache, error='first live word input')
    lib.write_text(original.replace('out:uint64_t*) value', 'out:uint64_t*) value(size_t)'))
    command('check', project, cache, error='product result uses its declared C type')
    lib.write_text(original.replace('struct Item', 'private record Item'))
    command('check', project, cache, error='needs repr C')
    lib.write_text(original.replace('end(data)', 'end(item)'))
    command('check', project, cache, error='named byte view')


def open_edits(tmp):
    """Inline and linked visitors receive the same exclusive object and range."""
    project = tmp/'visitor'
    project.mkdir()
    manifest = """[package]
name = "visitor"
version = "1"
[exports]
apply = "vive_apply"
open_rows = "vive_rows"
total = "vive_total"
[native]
inline = ["vive_apply", "vive_rows"]
headers = { "visitor@1/lib.vive" = "tally.h" }
"""
    source = """places: word
record Item repr C tag:u8 count:word derive copy forget
interface Visitor
  fn advance(self:ref<Self>, edit current:Item, edit others:mutview<Item>) -> seen:word
dynamic Observer = Visitor
extern c noescape tally(item:ref<Item>, count:word) -> seen:word = host_tally
private fn add_count(item:ref<Item>, count:word) -> seen:word = tally(item, count)?
fn total(items:slice<Item>) -> seen:word
  acc = 0
  for item in &items
    acc = add_count(item, acc)?
  return acc
fn apply(src:ref<Observer>, edit item:Item, edit items:mutview<Item>) -> seen:word
  count := src.advance(edit item, edit items)?
  return add_count(&item, count)?
fn open_rows(src:ref<Observer>, edit item:Item, edit data:mutbytes, n:word) -> seen:word
  let rows:mutview<Item>
  view.open rows data 0 n ?
  return apply(src, edit item, edit rows)?
"""
    toml, lib = project/'vive.toml', project/'lib.vive'
    toml.write_text(manifest)
    lib.write_text(source)
    cache = tmp/'visitor-cache'
    command('emit', project, cache, '-o', tmp/'denied', error='requires host trust')
    toml.write_text(manifest + 'trust = ["visitor@1/lib.vive"]\n')
    (project/'tally.h').write_text("""#pragma once
#include "limit.h"
#ifdef __cplusplus
extern "C" {
#endif
static inline bool host_tally(const vv_obj_Item *item, uint64_t count, uint64_t *seen) {
    *seen = item->field_count + count;
    return item->field_count < LIMIT;
}
#ifdef __cplusplus
}
#endif
""")
    client = tmp/'visitor.c'
    client.write_text("""#include "visitor.h"
#include <assert.h>

static bool advance(const void *state, vv_obj_Item *current, vv_obj_Item *others,
                    size_t length, uint64_t *seen) {
    ++current->field_count;
    if (length) others[length - 1].field_tag = 7;
    else assert(!others);
    *seen = length;
    return *(const bool *)state;
}

int main(void) {
    static const vv_obj_Observer_vtable table = {advance};
    bool accept = true;
    const vv_obj_Observer observer = {&accept, &table};
    vv_obj_Item items[3] = {0};
    uint64_t seen = 99;
    assert(vive_apply(&observer, items, items + 1, 2, &seen));
    assert(items[0].field_count == 1 && items[2].field_tag == 7 && seen == 3);
    accept = false;
    assert(!(vive_apply)(&observer, items, items + 1, 1, &seen));
    assert(items[0].field_count == 2 && items[1].field_tag == 7 && seen == 3);
    assert(!vive_apply(&observer, items, items, 1, &seen));
    accept = true;
    uint8_t *unaligned = (uint8_t *)(items + 1) + 1;
    assert(!vive_rows(&observer, items, unaligned, sizeof *items, 1, &seen));
    assert(items[0].field_count == 2);
    assert(vive_rows(&observer, items, unaligned, sizeof *items, 0, &seen));
    assert(items[0].field_count == 3 && seen == 3);
    assert(vive_apply(&observer, items, items + 1, 1, &seen) == (4 < LIMIT));
    assert(items[0].field_count == 4 && seen == (4 < LIMIT ? 5 : 3));
    assert((vive_apply)(&observer, items, items + 1, 1, &seen) == (5 < LIMIT));
    assert(items[0].field_count == 5 && seen == (5 < LIMIT ? 6 : 3));
    items[1].field_count = items[0].field_count;
    items[0].field_count = 2;
    assert(vive_total(items, 3, &seen) == (5 < LIMIT));
    assert(seen == (5 < LIMIT ? 7 : 3));
}
""")
    # Changing a transitive include updates the library and both inline callers.
    for cc, limit in [('cc', 4), ('c++', 6)]:
        (project/'limit.h').write_text(f'#define LIMIT {limit}\n')
        plan = command('build', project, cache, '--kind', 'static', '--header', tmp/'visitor.h', '-o', tmp/'visitor.a')
        assert plan['imported_bodies']['vive_total']
        subprocess.run([cc, '-O2', '-I', ROOT/'core/runtime', '-I', project,
                        client, tmp/'visitor.a', '-o', tmp/'visit'], check=True)
        subprocess.run([tmp/'visit'], check=True)
    lib.write_text(source.replace('tag:u8', 'tag:bool'))
    command('check', project, cache, error='open edits require unrestricted elements')


def archived_lender(tmp):
    """The packed reader and the local writer must agree on the buffer's disposer."""
    lib, app, cache = tmp/'catalog', tmp/'catalog-client', tmp/'catalog-cache'
    lib.mkdir()
    app.mkdir()
    trust = '[native]\ntrust = ["catalog@1/lib.vive"]\n'
    (lib/'vive.toml').write_text('[package]\nname="catalog"\nversion="1"\n' + trust)
    (lib/'lib.vive').write_text("""type Labels = bytes[]
dynamic Reader catalog
  get -> offsets:&buffer<u8>, labels:Labels
fn read_label(r:ref<Reader>) -> first:word
  offsets, labels = r.get()?
  label := labels[word(offsets[0])]
  return word(label[0])
""")
    command('pack', lib, cache, '-o', tmp/'catalog.vpkg')
    (app/'vive.toml').write_text("""[package]
name = "client"
version = "1"
[dependencies]
catalog = { artifact = "../catalog.vpkg" }
[exports]
select_label = "vive_select"
read_label = "vive_read"
""" + trust)
    (app/'lib.vive').write_text("""fn select_label(edit offsets:buffer<u8>)
  buffer.reserve offsets 1 ?
  chosen := u8(1)
  buffer.put offsets chosen ?
""")
    command('build', app, cache, '--kind', 'static', '--header', tmp/'labels.h', '-o', tmp/'labels.a')
    client = tmp/'labels.c'
    client.write_text("""#include "labels.h"
#include <assert.h>
static bool get(const void *p, const vv_buffer_state **offsets, const vv_bytes **labels, size_t *n) {
    static const uint8_t bytes[] = {42};
    static const vv_bytes rows[] = {{NULL, 0}, {bytes, sizeof bytes}};
    *offsets = p;
    *labels = rows;
    *n = 2;
    return true;
}
int main(void) {
    vv_buffer_state offsets = {0};
    const vv_obj_Reader_vtable table = {get};
    const vv_obj_Reader reader = {&offsets, &table};
    uint64_t value = 0;
    assert(vive_select(&offsets) && vive_read(&reader, &value) && value == 42);
    vv_buffer_state_dispose(&offsets);
}
""")
    subprocess.run(['cc', '-I', ROOT/'core/runtime', client, tmp/'labels.a', '-o', tmp/'read'], check=True)
    subprocess.run([tmp/'read'], check=True)


def filtered_catalog(tmp):
    """Changing an excluded member also changes the following members' ordinals."""
    book, app, cache = (tmp / name for name in ("lanes", "operations", "lanes-cache"))
    book.mkdir()
    app.mkdir()
    (book / 'vive.toml').write_text('[package]\nname="lanes"\nversion="1"\n')
    manifest = '[package]\nname="operations"\nversion="1"\n[dependencies]\nlanes={path="../lanes"}\n'
    (app / 'lib.vive').write_text("""static codes Parts =
  static for member in Operation
    static let lane = Operation::{member}.lane
    static if lane == Lane::Single
      member
    static else
      static if lane == Lane::Pair
        static let span = nameof(Lane, lane)
        (lo_{member}_{span} hi_{member}_{span})

family PairEnd name
  static let position = Parts::hi_{name}_Pair
  fn end_{name} -> :word = position

static for key in Operation
  static if Operation::{key}.lane == Lane::Pair
    instantiate PairEnd key
  static else
    fn end_{key} -> :word = 0

fn last -> :word = end_Scale()? + end_Move()?
fn route -> :word
  static let selected = Route::Pair.lane + Route::Single.lane
  return selected
fn flags -> :word
  static let selected = Operation::Move.bits + Operation::Copy.bits + Operation::Scale.bits
  return selected
""")
    for mode, expected in (("Hidden", 2), ("Single", 3)):
        (book / 'lib.vive').write_text(f"""codes Lane = Hidden Single Pair=9
codes Operation columns lane:u8<Lane>={mode} bits:u16<Lane.mask>=0
  Copy Single {mode}
  Move
  Scale Pair Pair
codes Route columns lane:u8<Lane>=..
  (Single Pair)
""")
        command('pack', book, cache, '-o', tmp/'lanes.vpkg')
        for dep in (manifest, manifest.replace('path="../lanes"', 'artifact="../lanes.vpkg"')):
            (app / 'vive.toml').write_text(dep)
            assert command('run', app, cache, '--entry', 'last') == {'status': 'ok', 'result': expected}
            assert command('run', app, cache, '--entry', 'route') == {'status': 'ok', 'result': 10}
            bits = 513 if mode == "Hidden" else 514
            assert command('run', app, cache, '--entry', 'flags') == {'status': 'ok', 'result': bits}
    source = book / 'lib.vive'
    source.write_text(source.read_text().replace('bits:u16', 'bits:u8'))
    command('pack', book, cache, '-o', tmp/'lanes.vpkg', error="'Lane::Pair.mask' does not fit u8")


def package_codes(tmp):
    """A C enum and Vive dispatch share ordinals even without provider bodies."""
    tags, app, cache = tmp/'tags', tmp/'dispatch', tmp/'dispatch-cache'
    tags.mkdir()
    app.mkdir()
    (tags/'vive.toml').write_text('[package]\nname="tags"\nversion="1"\n')
    # The two mutually importing readers both depend on an earlier projection.
    palette = tags/'palette.vive'
    colors = """static codes ColorDark c
  columns
    key:bytes
  static for (shade, key) in [(Blue, "sky"), (Black, "ink")]
    shade key
end
"""
    palette.write_text(colors)
    (tags/'codes.vive').write_text('imports palette getter\n'
                                  'record EntrySize Large:u8 derive copy forget\n'
                                  'record Sizes<T> Small:T Large:T derive copy forget\n'
                                  'private record Hidden Large:word derive copy forget\n'
                                  'codes Limit c lookup read_limit\n  columns id:u8 = 0 a:f32 b:f64\n  (Low Floor) id: 7 -0.0 0.5\nend\n'
                                  'namespace kind\ncodes Kind c VIVE_CODES_KIND lookup decode = '
                                  'Other ITEM Small=0x21 Large Sqall '
                                  'FirstTag MultiwordTestCase=65535 MultiwordTestCode\n')
    (tags/'getter.vive').write_text("""import codes.vive
columns: kind fallback:u8<Kind> label:bytes
private proc advance in n:word ok = err =
columns:
  add n n 1
signature: return ok
end
codes Channel c VIVE_CODES_CHANNEL lookup channel by label columns kind = Large fallback label = one
  First Small Other
  Second Other label: ("\\xff" "A\\0" "7")
codes ChannelKey lookup io_key by spelling
  columns spelling:bytes
  (input output) ("io/" .. "\\0")
end
table Calibration
  columns value:f32 offset group:u16
  -0.0 22 33
  1.000000059604644775390625000000000001 32000 65535
end
table adjustment f64
  -0.0 1/4
end
codes Sample c VIVE_CODES_SAMPLE
  columns gain:f32 delay:f64=0 note:bytes=""
  Zero -0.0 -5e-324 ""
  Near 1.00000005960464477539062500001 -1.00000000000000011102230246251565404236316680908203126 "x"
  Far 1e999 -0.0 note: "x"
  Whole 18014399583223809 -16 "x"
  TieDown 16_777_217/16_777_216 9007199254740993/9007199254740992 "x"
  TieUp -16777219/16777216 -9007199254740995/9007199254740992 "x"
  Third -0/7 1/3 "x"
end
codes BaseGroups = Light=17
static codes Groups =
  static for group wire in BaseGroups
    group=wire
  Dark=3
columns: key:bytes group:u8<Groups> id:u8 label:bytes
codes ColorLight
  columns key=bright
  Yellow
end
static codes Index c lookup index_key by label columns group id:u16 label
  order by name
  /* Hidden directives
  static for member in Unknown
    member 1 1 "hidden"
  */
  static for (kind,book) in [
    (Light, ColorLight),
    (Dark, ColorDark),
  ]
    static for (member,text) in {book}
      member kind {book}::{member} text
static codes Tokens lookup token_key
  columns row:u16
  order by name
  static for member in Index
    (alias_{member} member) Index::{member}
end
arithmetic wrapping
static for (member,n) in Tokens
  arithmetic checked
  private fn token_{member}() -> value:word = n
fn next_token tag:word -> value:word
  next = tag + 1
  static for member in Tokens
    if next == Tokens::{member}
      return token_{member}()?
  fail
arithmetic checked
record Counts cells:array<word,Kind.len> marks:array<word,Limit.len> derive copy forget
fn mark(edit slot:word)
  slot = 1
type Size = EntrySize
family Select operation
  fn operation() -> result:word
    let tag:u8
    tag = Kind::Small
    let Kind:Size
    pack Kind tag
    return Word(Kind.Large)
""")
    (tags/'labels.vive').write_text('''frame module labels;
codes(Pieces) {
  columns(value:bytes);
  Initial("\\xffA");
  Ending("\\x007");
}
codes(Labels) {
  columns(label:bytes,ordinal:u16<Labels> = First);
  First("one", ordinal: First);
}
codes(Variant) {
  columns(current = First,kind:u8<Labels> = First);
  (Start Resume)(kind: First);
}
''')
    # Both declaration syntaxes must also work from an archived header.
    reporting = """codes: Groups, Limit
static codes ReportedKey lookup key_reported by text columns text:bytes
  static for (part,tag) in [(Pieces,Ending)]
    (first second) (.. "/" ..Labels.label ..{part}.value {part}::tag.value)
static for (member,wire,_,_) in Channel
  private fn reported_{member}() -> n:word = wire
private fn reported_at_end(row: ref<array<word,Kind::Small>>) -> value:word = row[32]?
private fn reported_channel(row:ref<array<word,Channel.len>>) -> value:word = row[1]?
private fn reported_count(rows:ref<array<Counts,Index.len>>) -> n:word = rows[2].cells[7]?
private fn keys<T>(row:ref<Sizes<T>>) -> result:word
  n = 0
  static for f in [Large Small]
    label = nameof(row.f)
    n = 100 * n + kind_decode(label)?
  return n
fn reported() -> value:word
  gain := Calibration_value[1]
  loss := adjustment[0]
  guard gain.bits == 0x3f800001 && loss.bits == 0x8000000000000000
  guard Calibration_group[1] == 65535 && Calibration_offset[1] == 32000
  sizes = Sizes<word>(0,0)
  guard keys<word>(&sizes)? == 3433
  low = Limit_a[::Low]
  high = Limit_b[::Floor]
  guard read_limit("Floor")? == 1 && Limit_id[1] == 7
  guard Variant_current[0] == Labels::First
  guard Variant::Resume == 1 && Variant_kind[1] == Labels::First
  guard Limit_id[0] == 7 && low.bits == 0x80000000 && high.bits == 0x3fe0000000000000
  guard Kind.len == 8 && Index.len == 3
  guard next_token(18446744073709551615)? == 0
  guard next_token(1)? == 2
  guard token_key("Black")? == 0, token_key("alias_Blue")? == 4, Tokens_row[4] == 1
  guard index_key("ink")? == 0
  guard Index_group[0] == 3 && Index_id[0] == 1
  guard index_key(Index_label[2])? == 2
  guard io_key("io/input\\0")? == 0, io_key("io/output\\0")? == 1
  guard key_reported("second/one\\xffA\\x007\\x007")? == 1
  guard Index_group[2] == 17 && Tokens_row[2] == 2
  static for (_,left) in Groups
    static for (_,right) in Groups
      if left < right
        guard left == ::Dark
  sum = 0
  static for (member,text,ordinal) in Labels
    guard Labels::{member} == ordinal
    guard channel(text)? == Channel::{member}
  empty := Sample::Zero.note
  guard !empty.len
  guard index_key(ColorLight::Yellow.key)? == 2
  static for (member,wire,fallback,text) in Channel
    guard fallback == Kind::Other
    guard kind_decode(nameof(Kind, wire))? == wire
    guard channel(text)? == Channel::{member}
    guard channel(Channel::{member}.label)? == Channel::{member}
    guard reported_{member}()? == wire
    sum = sum * 100 + wire
  let counts:array<Counts,3>, cells:array<word,Kind.len>, marks:array<word,Limit.len>
  array.fill cells sum
  array.fill marks sum
  item = Counts(move cells, move marks)
  mark(edit item.marks[::Floor])?
  guard item.marks[1] == 1
  array.fill counts item
  guard reported_count(counts)? == sum
  let row:array<word,33>
  array.fill row sum
  return reported_at_end(row)?
"""
    (tags/'lib.vive').write_text("""imports getter palette
import labels.vive
instantiate Select selected
""" + reporting)
    assert command('run', tags, cache, '--entry', 'reported') == {'status': 'ok', 'result': 3334}
    assert command('run', tags, cache, '--entry', 'selected') == {'status': 'ok', 'result': 33}
    (app/'vive.toml').write_text('[package]\nname="dispatch"\nversion="1"\n'
        '[dependencies]\ntags={artifact="../tags.vpkg"}\n[exports]\nsize="vive_size"\n'
        'read_kind="vive_read"\nknown="vive_known"\nsubset="vive_subset"\nrank="vive_rank"\nspell="vive_spell"\nreplay="vive_replay"\nroute="vive_route"\ncolor_id="vive_color"\nsample="vive_sample"\n')
    (app/'lib.vive').write_text("""family Choose(big)
  fn size tag:word -> value:word
    match tag
      Kind::ITEM | Kind::Small => 4
      big => 8
      _ => fail
instantiate Choose(Kind::Large)
fn read_kind name:bytes -> tag:word = kind_decode(name)?
fn known tag:word -> yes:word = tag in Kind::*
fn subset tag:word -> yes:word
  codes: Kind
  if tag in Kind::[] || tag in ::[Large, ITEM, Large]
    return 1
  return 0
fn spell tag:word -> value:word
  text = nameof(Kind, tag)
  return kind_decode(text)?
fn rank tag:word -> position:word
  codes: Kind
  i = 0
  static for member in Kind
    if tag == ::{member}
      return i
    i = i +% 1
  fail
fn color_id name:bytes -> id:word = index_key(name)?
fn route name:bytes -> kind:word
  id = channel(name)?
  Channel = nameof(Channel, id)
  guard Channel.len == 5 + id
  guard channel(Channel_label[id])? == id
  return Channel_kind[id]
fn sample(id:word) -> gain:word, delay:word
  note = Sample_note[id]
  guard note.len == (id != 0)
  x = Sample_gain[id]
  y = Sample_delay[id]
  return x.bits, y.bits
""" + reporting.replace('reported', 'replay').replace('ReportedKey','ReplayKey'))
    (tmp/'use.c').write_text("""#define SPELL(name, ...) #name,
#define TABLE(name, macro, rows, columns) \\
    static const char *const names_##name[rows] = { macro(SPELL) }; \\
    enum { columns_##name = columns };
#define VIVE_CODE_TABLES(tables) tables(TABLE)
#include "tags.h"
#include <string.h>
#define SAMPLE(name, id, a, b, note) {a, b},
static const struct { float gain; double delay; } values[] = { VIVE_CODES_SAMPLE(SAMPLE) };
enum Kind { VIVE_MEMBERS(KIND) };
enum Limit { VIVE_MEMBERS(LIMIT) };
static const char *const names[] = { VIVE_NAMES(KIND) };
static const char *const dark[] = { VIVE_VALUES(COLOR_DARK) };
#define PAIR(name, index, group, id, label) {group,id},
static const int colors[][2] = { VIVE_CODES_INDEX(PAIR) };
#define COLOR_LABEL(name, index, group, id, label) label,
static const char *const labels[] = { VIVE_CODES_INDEX(COLOR_LABEL) };
#define ROW(name, id, kind, fallback, label) {kind, fallback, label},
static const struct { int kind, fallback; const char *label; } channels[] = { VIVE_CODES_CHANNEL(ROW) };
int main(int argc, char **argv) {
    uint64_t n;
    if (columns_Kind || columns_ColorDark != 1 || columns_Sample != 3) return 1;
    if (sizeof names_Sample / sizeof *names_Sample != 7 || strcmp(names_Kind[2], "Small")) return 1;
    if (argc != 3 || strcmp(labels[2], argv[1])) return 1;
    if (!vive_color((const uint8_t *)argv[1], strlen(argv[1]), &n) || n != 2) return 1;
    if (vive_color((const uint8_t *)argv[2], strlen(argv[2]), &n)) return 1;
    const uint32_t gains[] = {0x80000000, 0x3f800001, 0x7f800000, 0x5a800001,
                              0x3f800000, 0xbf800002, 0x80000000};
    const uint64_t delays[] = {0x8000000000000001, 0xbff0000000000001, 0x8000000000000000, 0xc030000000000000,
                               0x3ff0000000000000, 0xbff0000000000002, 0x3fd5555555555555};
    const unsigned size = sizeof gains / sizeof gains[0];
    for (unsigned i = 0; i < size; ++i) {
        uint32_t gain;
        uint64_t delay, a, b;
        memcpy(&gain, &values[i].gain, sizeof gain);
        memcpy(&delay, &values[i].delay, sizeof delay);
        if (gain != gains[i] || delay != delays[i]) return 1;
        if (!vive_sample(i, &a, &b) || a != gain || b != delay) return 1;
    }
    uint64_t a = 1, b = 2;
    if (vive_sample(size, &a, &b) || a != 1 || b != 2) return 1;
    if (!vive_replay(&n) || n != 3334) return 1;
    if (Large != 34 || MultiwordTestCode != 65536) return 1;
    if (Low != 0 || Floor != 1) return 1;
    if (strcmp(names[2], "Small") || strcmp(names[3], "Large")) return 1;
    if (strcmp(dark[0], "sky") || strcmp(dark[1], "ink")) return 1;
    if (!vive_known(Large, &n) || !n || !vive_known(32, &n) || n) return 1;
    if (!vive_subset(Large, &n) || !n || !vive_subset(ITEM, &n) || !n) return 1;
    if (!vive_subset(Small, &n) || n || !vive_subset(UINT64_MAX, &n) || n) return 1;
    const unsigned char *label = (const unsigned char *)channels[1].label;
    if (colors[0][0] != 3 || colors[0][1] != 1 || colors[2][0] != 17) return 1;
    if (channels[0].fallback != Other || channels[1].fallback != Other) return 1;
    if (!vive_route(label, 4, &n) || n != Large || n != channels[1].kind) return 1;
    if (vive_route((const uint8_t *)"Second", 6, &n) || n != Large) return 1;
    if (label[0] != 255 || label[1] != 'A' || label[2] || label[3] != '7') return 1;
    #define CHECK(name, id) if (!vive_read((const uint8_t *)#name, sizeof(#name)-1, &n) || n != id) return 1;
    VIVE_CODES_KIND(CHECK)
    #define ROUNDTRIP(name, id) if (!vive_spell(id, &n) || n != id) return 1;
    VIVE_CODES_KIND(ROUNDTRIP)
    n = 17;
    if (vive_spell(32, &n) || vive_spell(UINT64_MAX, &n) || n != 17) return 1;
    uint64_t index = 0;
    #define RANK(name, id) if (!vive_rank(id, &n) || n != index++) return 1;
    VIVE_CODES_KIND(RANK)
    const uint8_t *name = (const uint8_t *)" MultiwordTestCode" + 1;
    if (!vive_read(name, 17, &n) || n != MultiwordTestCode) return 1;
    n = 17;
    if (vive_read(name, 0, &n) || vive_read(name, 16, &n) || n != 17) return 1;
    if (vive_read((const uint8_t *)"MultiwordTestCade", 17, &n) || n != 17) return 1;
    if (vive_read((const uint8_t *)"S\\0all", 5, &n) || n != 17) return 1;
    return !(vive_size(Large, &n) && n == 8 && vive_size(ITEM, &n) && n == 4);
}
""")
    # The cached provider, derived labels and header-only consumer
    # all follow a change to the imported default and its undo.
    getter = tags/'getter.vive'
    original = getter.read_text()
    for default, name, absent in (('bright', 'bright', 'Yellow'), ('..', 'Yellow', 'bright'), ('bright', 'bright', 'Yellow')):
        getter.write_text(original.replace('key=bright', 'key=' + default))
        command('pack', tags, cache, '-o', tmp/'tags.vpkg')
        command('build', app, cache, '--kind', 'static', '--header', tmp/'tags.h', '-o', tmp/'libtags.a')
        for cc in ('cc', 'c++'):
            subprocess.run([cc, tmp/'use.c', tmp/'libtags.a', '-o', tmp/'use'], check=True)
            subprocess.run([tmp/'use', name, absent], check=True)

    source = app/'lib.vive'
    valid = source.read_text()
    source.write_text(valid.replace('{part}::tag.value', 'Labels::First.ordinal'))
    command('check', app, cache, error="expected a bytes column 'Labels::First.ordinal'")
    source.write_text(valid.replace('{part}::tag.value', 'Pieces::Absent.value'))
    command('check', app, cache, error="unknown code 'Pieces::Absent'")
    source.write_text(valid.replace('..Labels.label', '..Labels.ordinal'))
    command('check', app, cache, error="expected a bytes column 'Labels.ordinal'")
    source.write_text(valid.replace('..Labels.label', '..ReplayKey.text'))
    command('check', app, cache, error="unknown code family 'ReplayKey'")
    source.write_text(valid + 'codes: Channel, Labels\nfn ambiguous() -> tag:word\n  static for member in [First]\n    tag = ::member\n')
    command('check', app, cache, error="ambiguous code '::First'")
    for invalid, error in (('::[Missing]', "unknown code 'Kind::Missing'"),
                           ('Missing::[]', "unknown code family 'Missing'")):
        source.write_text(valid.replace('Kind::[]', invalid))
        command('check', app, cache, error=error)
    source.write_text(valid.replace('nameof(row.f)', 'nameof(row.Missing)'))
    command('check', app, cache, error="unknown field 'Missing'")
    source.write_text(valid + 'fn hidden(r:ref<Hidden>) -> n:word = kind_decode(nameof(r.Large))?\n')
    command('check', app, cache, error="unknown record 'Hidden'")
    source.write_text(valid)

    codes = tags/'codes.vive'
    original = codes.read_text()
    palette.write_text("import codes.vive\n" + colors)
    command('check', tags, cache, error="unknown code family or record 'ColorDark'")
    palette.write_text(colors)
    codes.write_text(original.replace('imports palette getter', 'import getter.vive'))
    command('check', tags, cache, error="unknown code family or record 'ColorDark'")
    row = next(n for n, text in enumerate(original.splitlines(), 1) if '(Low Floor)' in text)
    codes.write_text(original.replace('(Low Floor)', '(Low Low)'))
    command('check', tags, cache, error=f"line {row}: duplicate code 'Limit::Low'")
    codes.write_text(original)
    getter = tags/'getter.vive'
    original = getter.read_text()
    getter.write_text(original.replace('Light=17', 'Light=17 Extra=3'))
    command('check', tags, cache, error="duplicate value 3 in 'Groups'")
    getter.write_text(original.replace('  Yellow\n', '  Black\n'))
    command('check', tags, cache, error="duplicate code 'Index::Black'")
    getter.write_text(original.replace('columns key', 'columns kind'))
    command('check', tags, cache, error="missing type for code column 'kind'")
    getter.write_text(original.replace('= Large fallback', '= MultiwordTestCode fallback'))
    command('check', tags, cache, error="Channel_kind: 'Kind::MultiwordTestCode' does not fit u8")
    for value, error in (('ky', "fragment 'ky': expected a quoted byte literal"),
                         (r'"\x4" "1"', 'expected two hex digits')):
        getter.write_text(original.replace('"io/" ..', '"io/" ' + value))
        command('check', tags, cache, error=error)
    for key, error in ((r'"\xff\x41\07"', "duplicate"), ('""', "empty")):
        getter.write_text(original.replace('label = one', 'label = ' + key))
        command('check', tags, cache, error=error + " lookup key")
    for invalid in ('1e-', '0x80000000', '1/0', '-2/-3', '1.5/3'):
        getter.write_text(original.replace('Zero -0.0', 'Zero ' + invalid))
        command('check', tags, cache, error="Sample_gain: expected a decimal f32 literal")
    for cells, label in (('missing: Small Other', 'missing'), ('fallback: Other', 'fallback'),
                         ('kind: Small kind: Large Other', 'kind'), ('Other label:', 'label'),
                         ('Other label: "one" kind: Small', 'kind')):
        getter.write_text(original.replace('First Small Other', 'First ' + cells))
        command('check', tags, cache, error=f"'{label}:'")
    row = original.splitlines().index('  First Small Other') + 1
    for value, error in (("MultiwordTestCode", f"line {row}: Channel_kind: 'Kind::MultiwordTestCode' does not fit u8"),
                         ("Absent", "unknown code 'Kind::Absent'"),
                         ("Channel::Second", "expected a member of 'Kind'")):
        getter.write_text(original.replace('First Small', 'First ' + value))
        command('check', tags, cache, error=error)


def replacements(directory):
    root = directory / 'proposals'
    root.mkdir()
    first = root / 'first.vive'
    source = '''# αβ
places item:u8
fragment Reply()
  let item:u8
  item = 7
  return item
fn narrow() -> n:word
  expand Reply()
fn choose(flag:word) -> out:word
  if flag != 0 return 2
  let x:word
  x = flag
  return x
fn next_amount(x:u8) -> n:word
  let amount:word = word(x)
  amount += 1
  return amount
fn bounds(base:word) -> width:word
  first = base +% 3
  last = base +% 9
  return last -% first
fn visible(flag:word) -> out:word
  saved = flag +% 1
  ready:
  return saved
static table BoundsFields
  first, last
struct Bounds ..BoundsFields:word
struct Window bounds(*):Bounds
private type Row = Window
signature: row:&Row
signature Filter mask:word
fragment CheckMask(v)
  guard v != (0)
namespace sample for Window
fn read row ..Filter -> n:word
  expand CheckMask(mask)
  checked:
  return row.first & mask
fn use_bounds row ..Filter -> n:word = read(..)?
record Slot<T> first:T derive copy forget
fn slot<T>(row:&Slot<T>) -> n:T = row.first
static for name scalar in [tiny u8, big word]
  fn name(r:&Slot<scalar>) -> value:scalar = slot(r)?
'''
    first.write_text(source)
    (root / 'second.vive').write_text('imports first\nplaces item:word\nfn wide() -> n:word\n  expand Reply()\n')
    (root / 'vive.toml').write_text('[package]\nname="app"\nversion="1"\nsources=["first.vive","second.vive"]\n'
                                   '[dependencies]\nstd = { modules = ["slot_pool"] }\n')

    def span(before, after):
        start = source.index(before)
        return dict(file=first.name, start=start, stop=start + len(before), text=after)

    proposed = [span('let item:u8', 'let item'), span('flag != 0', 'flag'), span('return 2', 'return 3'),
                span('flag != 0', '(flag)'), span('  let x:word\n  x = flag', '  x := flag')]
    header = source[source.index('fn read row'):source.index('fn use_bounds')]
    opened = header.replace('read row', 'read row(first)').replace('row.first', 'first')
    proposed.extend([span(header, opened), span(header, opened.replace('row(first)', 'from(first):&Row')),
                     span(header, 'private ' + opened), span(header, opened.replace('..Filter', 'edit mask:word'))])
    slot = 'fn slot<T>(row:&Slot<T>) -> n:T = row.first'
    bound = slot.replace('row:', 'row(first):').replace('row.first', 'first')
    proposed.extend([span(slot, bound), span('fn name', 'fn tiny')])
    proposed.extend([span('β', 'γ'), span('flag != 0', '('), span('fn narrow()', 'fn narrow(')])
    changes = directory / 'changes.json'
    changes.write_text(json.dumps(proposed))
    report = command('inspect', root, directory / 'cache', '--edits', changes)
    # The second expansion binds an unannotated item as word, changing its frame.
    assert report['trials'] == [False, True, False, True, True, True, False, False, False, True, False,
                                None, False, False], report
    assert report['selected'] == [1, 4, 5, 9] and report['joint'], report

    explained = command('inspect', root, directory / 'cache', '--edits', changes, '--explain')
    reasons = explained.pop('reasons')
    assert explained == report
    assert set(reasons) == {str(i) for i, same in enumerate(report['trials']) if not same}
    slot = reasons['0']
    assert (slot['procedure'], slot['file'], slot['line'], slot['column']) == ('wide', 'first.vive', 4, 3)
    assert slot['kind'] == 'locals' and 'item:word' in slot['reason']
    assert reasons['2']['kind'] == 'instruction'
    assert reasons['8']['kind'] == 'header' and 'edit mask:word' in reasons['8']['reason']
    assert reasons['10']['kind'] == 'mapping'
    assert reasons['11']['kind'] == 'unmatched' and reasons['11']['column'] == 4
    for i in ('12', '13'):
        assert reasons[i]['kind'] == 'reader' and 'S_SYNTAX' in reasons[i]['reason']

    bounds = '  first = base +% 3\n  last = base +% 9'
    visible = '  saved = flag +% 1\n  ready:\n  return saved'
    changes.write_text(json.dumps([
        span(bounds, '  first last := base +% 3, base +% 9'),
        span(visible, visible.replace('saved', 'prior')),
        span('bounds(base:word) -> width:word', 'bounds(base:word) -> length:word'),
    ]))
    args = ('inspect', root, directory / 'cache', '--edits', changes)
    assert command(*args)['selected'] == []
    report = command(*args, '--allow-local-renaming')
    assert report['trials'] == [True, False, False] and report['joint'], report

    # Expanding v to mask shifts both proposed spans by three characters.
    changes.write_text(json.dumps([span(' != (0)', ' != 0'), span(' != (0)', ' == 0')]))
    report = command(*args, '--explain')
    assert report['trials'] == [True, False] and report['joint'], report

    # Either edit keeps the increment wide. Together they refuse at 255.
    changes.write_text(json.dumps([span('let amount:word =', 'amount :='), span('word(x)', 'x')]))
    report = command(*args, '--explain')
    assert report['trials'] == [True, True] and report['selected'] == [0, 1], report
    assert not report['joint'] and report['reason'] and not report['reasons'], report


def literal_row_templates(tmp):
    api, app, cache = (tmp / name for name in ('rules', 'score', 'scores-cache'))
    api.mkdir()
    app.mkdir()
    policy = tmp / 'policy'
    policy.mkdir()
    (policy / "vive.toml").write_text('[package]\nname="policy"\nversion="1"\ntemplates=["lib.vive"]\n')
    (policy / "lib.vive").write_text("family RowPolicy\n  defaults word wrapping\n")
    table = api / 'rules.vive'
    (api / 'vive.toml').write_text('[package]\nname="rules"\nversion="1"\ntemplates=["rules.vive"]\n'
                                  '[dependencies]\npolicy={path="../policy"}\n')
    table.write_text('''static table Factors =
  left 2
  static for key coefficient in [left 3, right 5]
    (key, coefficient)
static table Shape
  left 7, right 0
static table Single
  left 1
static table Main
  score Factors
static table Extra
  scalar Single
static table Groups =
  static for name in [Main, Extra]
    name
defaults ..RowPolicy
family Scorer name collection
  fn name val left:word -> result:word
    right := left + 1
    result = Ordinal::name
    static for value factor in collection
      result +%= value *% factor
''')
    manifest = app / 'vive.toml'
    manifest.write_text('''[package]
name="score"
version="1"
[dependencies]
rules={path="../rules"}
[exports]
score="vive_score"
position="vive_position"
''')
    (app / 'lib.vive').write_text('''static codes Ordinal
  static for rows in Groups
    static for name _ in rows
      name
end
static for rows in Groups
  static for name rows in rows
    instantiate Scorer name rows
codes Tail = last=6 endmark=2
struct Pair
  ..Shape:word
  ..Tail:u8
fn position -> :word
  p := Pair(10 20 3 4)
  return p.right + p.last
''')

    def score():
        return command('run', app, cache, '--entry', 'score', '--inputs', '4')['result']

    def position():
        return command('run', app, cache, '--entry', 'position')['result']

    assert position() == 23
    table.write_text(table.read_text().replace('left 7, right 0', 'right 0, left 7'))
    assert position() == 13
    assert score() == 45
    table.write_text(table.read_text().replace('left 3', 'right 3'))
    assert score() == 48
    table.write_text(table.read_text().replace('Main, Extra', 'Extra, Main'))
    assert score() == 49
    command('pack', api, cache, '-o', tmp / 'rules.vpkg')
    manifest.write_text(manifest.read_text().replace('path="../rules"', 'artifact="../rules.vpkg"'))
    assert score() == 49 and position() == 13
    maximum = (1 << 64) - 1
    assert command('run', app, cache, '--entry', 'score', '--inputs', str(maximum))['result'] == maximum


def record_templates(tmp):
    # The field list is a dependency even when no Columns value survives lowering.
    api, app, cache = (tmp / name for name in ('schema', 'counter', 'record-cache'))
    api.mkdir()
    app.mkdir()
    rows = api / 'rows.vive'
    (api / 'vive.toml').write_text('[package]\nname="schema"\nversion="1"\ntemplates=["schema.vive"]\n')
    (api / 'schema.vive').write_text('pub imports rows\n')
    rows.write_text('''record Columns<T> first last:T derive copy forget
fn word_stride<T>(row:view<T>) -> wide:word
  width = 8
  if row.stride >= width return 1
  return 0
fragment CountColumns total order local col position
  static for (col, position) in order
    total += position + 1
''')
    manifest = app / 'vive.toml'
    manifest.write_text('''[package]
name = "counter"
version = "1"
[dependencies]
std = { modules = ["record_fields", "acquire", "bit_indices", "segments", "partition_point", "view_fold"] }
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
block_samples = "vive_block_samples"
grid_sum = "vive_grid_sum"
fill_cells = "vive_fill_cells"
partial_start = "vive_partial_start"
read_digits = "vive_digits"
edit_rows = "vive_edit_rows"
''')
    shutil.copyfile(Path(__file__).with_name('record-client.vive'), app / 'lib.vive')

    def read():
        return command('run', app, cache, '--entry', 'observation', '--inputs', '104')['result']

    assert command('run', app, cache, '--entry', 'compare_samples', '--inputs', '1')['result'] == 1
    assert read() == 3
    rows.write_text(rows.read_text().replace('first last', 'first middle last'))
    assert read() == 6
    command('emit', app, cache, '-o', tmp / 'units')
    rows.write_text(rows.read_text().replace('position + 1', 'position + 2'))
    assert read() == 9
    edit = command('emit', app, cache, '-o', tmp / 'units')
    assert edit['planned'] == ['vive_observe'], edit['planned']
    command('pack', api, cache, '-o', tmp / 'schema.vpkg')
    manifest.write_text(manifest.read_text().replace('path = "../schema"', 'artifact = "../schema.vpkg"'))
    library = tmp / 'record-client.so'
    command('build', app, cache, '-o', library)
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
        assert command('run', app, cache, '--entry', 'compare_samples', '--inputs', str(i))['result'] == same
    peaks = scalar(lib.vive_row_peaks, 1)
    assert peaks(0, ctypes.byref(result)) and result.value == 10
    assert not peaks(1, ctypes.byref(result)) and result.value == 10
    assert command('run', app, cache, '--entry', 'row_peaks', '--inputs', '0')['result'] == 10
    digits = scalar(lib.vive_digits, 1)
    assert digits(0, ctypes.byref(result)) and result.value == 2
    assert digits(2, ctypes.byref(result)) and result.value == 248
    assert not digits(3, ctypes.byref(result)) and result.value == 248
    edit = scalar(lib.vive_edit_rows, 1)
    # Failed range opens leave the source intact. A failed call keeps its edits.
    for count, value in enumerate((7, 114, 21, 7)):
        assert edit(count, ctypes.byref(result)) and result.value == value
        assert command('run', app, cache, '--entry', 'edit_rows', '--inputs', str(count))['result'] == value
    with (app / 'lib.vive').open('a') as source:
        source.write('\nfn float_difference(a b:slice<f32>) -> v:word = different(a,b)?\n')
    command('check', app, cache, error="'f32' is not an integer type")


def framed_windows(tmp):
    """A window has its own extent. Its lifetime ends on either call exit."""
    source = tmp/'windows.vive'
    source.write_text('''proc inspect in src:mutbytes start:word stop:word out?:word ok = out err =
surface {
  return tail(src[start..stop]);
}
end
private proc tail in part:bytes result?:word ok = result err =
surface {
  return Word(part[Word(part.len) - 1]);
}
end
proc scan in n:word out?:word ok = out err =
surface {
  total := Word(0);
  for i in 0..n {
    if i == 3 { break; }
    total = total + i;
  }
  if n < 2 { n = n + 3; }
  return total + n;
}
end
''')
    executable = ROOT/'core/.lake/build/bin/vive'
    for n, result in [(0,3), (1,4), (2,3), ((1<<64)-1,None)]:
        got = json.loads(subprocess.check_output([executable,'run',source,'scan',str(n)]))
        assert got == {'status':'err' if result is None else 'ok','result':result}, (n,got)
    generated = subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC','export',source,'inspect','vive_window'])
    c = tmp/'window.c'
    c.write_bytes(generated)
    lib = tmp/'window.so'
    subprocess.run(['clang','-std=c11','-shared','-fPIC','-I',ROOT/'core/runtime',c,'-o',lib],check=True)
    fn = ctypes.CDLL(str(lib)).vive_window
    word = ctypes.c_uint64
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,word,word,ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    for first, stop, expected in [(1,3,ord('c')), (0,4,ord('d')), (2,2,None), (3,2,None), (0,5,None)]:
        value = word(909)
        ok = fn(b'abcd',4,first,stop,ctypes.byref(value))
        assert (ok,value.value) == (expected is not None,909 if expected is None else expected)
    source.write_text('proc shift in n:word out?:word ok = out err =\nsurface {\n'
                      '  count := 1; return n >> count;\n}\nend\n')
    bad = subprocess.run([executable,'check',source],text=True,capture_output=True)
    assert bad.returncode == 1 and ':3:' in bad.stderr and 'S_INFERENCE' in bad.stderr, bad


def checked_offsets(tmp):
    """A quotient can guard a product. Replacing the count invalidates that proof."""
    file = tmp/'offset.vive'
    file.write_text('''proc position in start:word step:word count:word limit:word replace:word out?:word ok = out err =
surface {
  room := limit - start;
  if count > room / step { return; }
  if replace != 0 { count = start; }
  return start + count * step;
}
end
''')
    word = (1 << 64) - 1
    for start, step, count, cap, replace, expected in [
        (2,3,4,14,0,14), (2,3,4,13,0,None), (4,0,0,8,0,None),
        (word-8,4,2,word,0,word), (word-4,3,1,word,1,None),
    ]:
        result = subprocess.check_output([ROOT/'core/.lake/build/bin/vive','run',file,'position',
                                          *map(str,(start,step,count,cap,replace))],text=True)
        assert json.loads(result) == {'status':'err' if expected is None else 'ok','result':expected}


def main():
    with tempfile.TemporaryDirectory(prefix='vive-mixed-check-') as td:
        tmp=Path(td)
        framed_calls(tmp)
        renamed_edit(tmp)
        framed_call_graph(tmp)
        package_recursion(tmp)
        signed_view(tmp)
        package_spawn_permission(tmp)
        package_framed_peer(tmp)
        package_generated_peer(tmp)
        native_returns(tmp)
        open_edits(tmp)
        archived_lender(tmp)
        package_codes(tmp)
        filtered_catalog(tmp)
        replacements(tmp)
        record_templates(tmp)
        literal_row_templates(tmp)
        framed_windows(tmp)
        checked_offsets(tmp)
        p=tmp/'lib'
        shutil.copytree(FIXTURE,p)
        cache=tmp/'cache'
        manifest=p/'vive.toml'
        writable=p/'policy-core.vive'
        untouched=(p/'client.vive').read_bytes()
        # A reborrow names the public input even when the Core worker renames it.
        original=manifest.read_text()+'''\n"packet.valid" = "vive_valid"
[native.reborrow]
vive_valid = ["input"]
'''
        writable.write_text(writable.read_text().replace('input','row'))
        core=original.replace('"reader.vive",','"policy-core.vive", "reader.vive",').replace('["policy.vive"]','[]')
        consumer=tmp/'consumer'
        consumer.mkdir()
        app_manifest='''[package]
name="application"
version="1"
[[module]]
name="app"
surface=["main.vive"]
[dependencies]
packets={path="../lib"}
[exports]
"app.test"="vive_app_test"
'''
        (consumer/'main.vive').write_text('module app; import packet as wire;\n'
            'pub test(view input:Bytes,i:wire.Word)->Bool { return wire.valid(input,i); }\n')
        (consumer/'vive.toml').write_text(app_manifest)
        for name,config in [('surface',original),('core',core)]:
            manifest.write_text(config)
            library=tmp/(name+'.so')
            command('build',p,cache,'-o',library)
            native(library,'vive_packet_accept',CASES)
            for data,i,v in CASES:
                observed=command('run',p,cache,'--entry','packet.accept','--inputs','hex:'+data.hex(),str(i))
                assert observed=={'status':'ok','result':v},observed
            public=command('interface',p,cache)['modules']
            if name=='surface':
                initial=public
            else:
                assert public==initial
            out=tmp/('app-'+name+'.so')
            command('build',consumer,cache,'-o',out)
            native(out,'vive_app_test',CASES)
            graph = command('calls', consumer, cache, '--entry', 'app.test')
            root, = graph['roots']
            policy, = graph['nodes'][root]['calls']
            reader, = graph['nodes'][policy]['calls']
            assert graph['nodes'][reader]['sourceName'] == 'packet.read'
            assert graph['nodes'][reader]['inputs'] == {'input': 'bytes', 'index': 'word'}
            assert len(graph['nodes']) == 3
        assert (p/'client.vive').read_bytes()==untouched
        for option in ([],['--body','*'],['--no-summaries']):
            artifact=tmp/'packets.vpkg'
            command('pack',p,cache,*option,'-o',artifact)
            (consumer/'vive.toml').write_text(app_manifest.replace('path="../lib"','artifact="../packets.vpkg"'))
            out=tmp/f'packed-{len(option)}.so'
            command('build',consumer,cache,'-o',out)
            native(out,'vive_app_test',CASES)
        base=writable.read_text()
        writable.write_text(base.replace('set answer 1','set answer 2'))
        command('check',p,cache,error='cannot establish ok word')
        writable.write_text(base)
        manifest.write_text(original)
        # A third outcome in the Surface implementation must not become Short.
        manifest.write_text(original.replace('"reader.vive", ','').replace('"policy.vive"]','"policy.vive","reader-surface.vive"]'))
        s=p/'reader-surface.vive'
        s.write_text('module packet; implements read(input,index) { return Found(index); }')
        command('check',p,cache)
        s.write_text('module packet; implements read(input,index) { return Found(index+1); }')
        command('check',p,cache,error='can trap')
        print('Both body languages, 12 Reference observations, 42 native observations, compiled imports, and refinement/trap diagnostics passed.')


if __name__=='__main__':
    main()
