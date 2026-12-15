"""Check linked calls, recursion and the shared interface for each implementation."""
import ctypes
import subprocess
import sys

from check import ROOT, invoke, run
from scoped_imports import package
from import_templates import pack_dependency

sys.path.insert(0, str(ROOT / "python"))
from vive.ffi import Bindings


def run_host(app, source):
    lib = app / "host.a"
    invoke(app, app.parent / "cache", "build", "--kind", "static", "-o", lib, "--header", app / "host.h")
    (app / "client.c").write_text('#include "host.h"\n' + source)
    subprocess.run(["cc", "-std=c11", "-I", ROOT / "core/runtime", app / "client.c", lib, "-o", app / "check"], check=True)
    subprocess.run([app / "check"], check=True)


def template_delegates(work):
    """A generated callback, mapper and cleanup keep the file that supplied their target."""
    firm = package(work, "firm", """import rates (price)
extern c noescape fn observe(x:word) = note
fn release(x:word)
  observe(x +% 1)?
type Kind = word
fn target<T>(x:&T):word => 7
fn adjust(edit x:word)
  x = x +% 1
pub family Install callback K
  pub map bump u8 u8 adjust
  extern c noescape fn home(n:&word) -> value:word = visit via target<Kind>
  extern c noescape fn given(n:&K) -> value:word = visit via callback<K>
  pub opaque mobile record Item dispose via `release` value:word
  pub fn execute(x:word):word
    item := Item(x)
    drop item
    n := K(x)?
    return home(&x)? *% 100 +% given(&n)?
fn total(a b:word):word => a +% b
pub family Scoped
  fn price(n:word):word => 91
  fn word<T>(x:&word):word => total(3,price(4)?)?
  extern c noescape fn stored(x:&word) -> value:word = visit via word<word>
""")
    (firm / "rates.vive").write_text("pub fn price(n:word):word => n +% 7\n")
    app = package(work, "client", """import firm (Install)
extern c noescape fn observe(x:word) = note
fn release(x:word)
  observe(x +% 9)?
type Kind = u8
fn target<T>(x:&T):word => 99
fn price(n:word):word => 17
fn adjust(edit x:word)
  x = x +% 9
instantiate Install target Kind
namespace lane
  instantiate firm.Scoped
  extern c noescape fn current(x:&word) -> value:word = visit via word<word>
  pub fn pair(x:word):word => current(&x)? *% 100 +% stored(&x)?
""", firm.name)
    with (firm / "vive.toml").open("a") as manifest:
        manifest.write('[native]\ntrust=["firm@1/lib.vive"]\n')
    with (app / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\nexecute="vive_execute"\nbump="vive_bump"\nlane_pair="vive_pair"\n'
                       '[native]\ntrust=["client@1/lib.vive","firm@1/lib.vive"]\n')
    pack_dependency(firm, app)
    run_host(app, """
static uint64_t cleaned;
bool note(uint64_t x) { cleaned = x; return true; }
bool visit(bool (*fn)(void *, uint64_t *), void *ctx, uint64_t *out) { return fn(ctx, out); }
int main(void) {
    uint64_t result;
    uint8_t in = 42, out;
    if (!vive_execute(42, &result) || result != 799 || cleaned != 43) return 1;
    if (!vive_pair(42, &result) || result != 1414) return 2;
    return !vive_bump(&in, 1, &out, 1, &result) || out != 43 || result != 1;
}
""")


def callback_owner(tmp):
    """A transfer to a refusing C callback still retires its owner exactly once."""
    app = package(tmp, "press", """pub opaque mobile record Ticket dispose c release_page page:word
pub interface Shop
  fn submit(self:&Self, take job:Ticket)
pub dynamic Printer = Shop
pub fn print(port:&Printer, page:word)
  job := Ticket(page)
  port.submit(move job)?
""")
    kiosk = package(tmp, "kiosk", "pub import press (Ticket as Stub, Printer, print)\n", "press")
    for root in (app, kiosk):
        with (root / "vive.toml").open("a") as manifest:
            manifest.write('[exports]\nprint="vive_print"\n[native]\ntrust=["press@1/lib.vive"]\n')
    invoke(kiosk, tmp / "cache", "build", "--kind", "static", "-o", kiosk / "host.a", "--header", app / "kiosk.h")
    run_host(app, '''
#include "kiosk.h"
static uint64_t released;
void release_page(uint64_t page) { released += page; }
static bool submit(const void *self, vv_take_Stub arg) {
    vv_owned_Stub ticket = {*arg.store, arg.drop};
    ticket.drop(&ticket.value);
    return false;
}
int main(void) {
    const vv_table_vv_obj_Printer methods = {submit};
    const vv_obj_Printer printer = {0, &methods};
    return vive_print(&printer, 11) || released != 11;
}
''')


def signature_providers(tmp):
    source = """pub record Cell repr C value:word derive copy forget
extern c noescape fn count() -> n:word = vv_owners_api
pub fn same(x:Cell) -> out:Cell
  n := count()?
  guard n > 0
  return x
"""
    pkg = package(tmp, "readings", source)
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\nsame="vive_same"\n[native]\nsignatures="api"\ntrust=["readings@1/lib.vive"]\n')
    emit = (pkg, pkg / "cache", "emit", "-o", pkg / "units")
    invoke(*emit)
    (pkg / "lib.vive").write_text(source.replace(" repr C", ""))
    invoke(*emit, error="'vv_owners_api' conflicts with package data")
    (pkg / "lib.vive").write_text(source.replace("vv_owners_api", "api"))
    invoke(*emit, error="'api' conflicts with package data")
    (pkg / "provider.h").write_text("static inline bool api(uint64_t *out) { *out = 1; return true; }\n")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('headers={"readings@1/lib.vive"="provider.h"}\n')
    invoke(pkg, pkg / "cache", "build", "--kind", "shared", "-o", pkg / "lib.so")


def provider_shapes(tmp):
    source = """extern c noescape fn count() -> n:word = host
extern c noescape fn add(x:word) -> n:word = host
pub fn one():word => count()?
pub fn two(x:word):word => add(x)?
"""
    pkg = package(tmp, "calls", source)
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\none="vive_one"\ntwo="vive_two"\n[native]\ntrust=["calls@1/lib.vive"]\n')
    emit = (pkg, pkg / "cache", "emit", "-o", pkg / "units")
    invoke(*emit, error="'host' has incompatible foreign parameter types")
    (pkg / "lib.vive").write_text(source.replace("= host", "= vive_two", 1))
    invoke(*emit, error="'vive_two' conflicts with a public package symbol")
    (pkg / "lib.vive").write_text(source.replace("=> add(x)?", "=> count()? + x"))
    invoke(*emit)


def provider_aliases(tmp):
    """Each C header sees its own Item, even when both callbacks inline together."""
    for name, ty in [("meter", "u8"), ("scale", "word")]:
        package(tmp, name, f"""pub record Item repr C value:{ty} derive copy forget
extern c noescape fn read(item:ref<Item>) -> value:word = read_{name}
pub fn get(item:ref<Item>):word => read(item)?
""")
    app = package(tmp, "weights", """pub import meter (Item as Light, get as low)
pub import scale (Item as Heavy, get as high)
pub record Sample repr C value:u8 derive copy forget
pub type Alias = Sample
pub record Box<T> repr C item:Light derive copy forget
pub fn total(a:ref<Box<slots<Sample>>>, b:ref<Heavy>):word => low(&a.item)? + high(b)?
""", "meter", "scale")
    with (app / "vive.toml").open("a") as manifest:
        manifest.write('''[exports]
total = "vive_total"
[native]
inline = ["vive_total"]
trust = ["meter@1/lib.vive", "scale@1/lib.vive"]
headers = {"meter@1/lib.vive" = "meter.h", "scale@1/lib.vive" = "scale.h"}
''')
    for name in ("meter", "scale"):
        (app / (name + ".h")).write_text(
            f"static inline bool read_{name}(const vv_obj_Item *item, uint64_t *out) {{\n"
            "    *out = item->field_value; return true;\n}\n")
    run_host(app, '''
int main(void) {
    vv_obj_Light item = {.field_value = 1};
    vv_obj_30_Box_3c_slots_3c_Sample_3e__3e_ a = {.field_item = item};
    vv_obj_Heavy b = {.field_value = 512};
    uint64_t total;
    return !(vive_total(&a, &b, &total) && total == 513);
}
''')


def renamed_edit(tmp):
    """The edit follows both members of a group and changes only on refusal."""
    p = tmp/'renamed'
    p.mkdir()
    manifest = '''[package]
language = "1"
name = "cursor"
version = "1"
[[module]]
name = "cursor"
interface = "interface.vive"
sources = ["step.vive"]
'''
    (p/'vive.toml').write_text(manifest + '[exports]\n"cursor.step" = "vive_step"\n')
    (p/'interface.vive').write_text('''pub signature Pair left right:word
pub fn step(..pair:Pair, edit offset:word) -> old:word ! next:word
''')
    (p/'step.vive').write_text('''implements step in a b pos before? after?
  eq a b else miss
  set before pos
  return ok
miss:
  add pos pos 1
  set after pos
  return err
end
''')
    invoke(p, tmp/'cache', 'build', '-o', tmp/'cursor.so')
    step = ctypes.CDLL(str(tmp/'cursor.so')).vive_step
    word = ctypes.c_uint64
    step.argtypes, step.restype = [word, word, ctypes.POINTER(word), ctypes.POINTER(word)], ctypes.c_bool
    pos, old = word(9), word(77)
    assert not step(3, 2, pos, pos) and pos.value == 9
    assert not step(3, 2, pos, old) and (pos.value, old.value) == (10, 77)
    assert step(2, 2, pos, old) and (pos.value, old.value) == (10, 10)
    observed = invoke(p, tmp/'cache', 'run', '--entry', 'cursor.step', '--inputs', '3', '2', '9')
    assert observed == {"status": "err", "result": None, "error": 10, "edits": {"offset": 10}}

    # Only the public label changes. The separate worker uses positional slots.
    (p/'vive.toml').write_text(manifest + '[[exports]]\naliases={"cursor.step"="vive_step"}\n'
        'value_roots=true\n[native]\nseparate=["step.vive#cursor.step"]\nsignatures="cursor_api"\n')
    interface = (p/'interface.vive').read_text()
    for label in ("previous", "old"):
        (p/'interface.vive').write_text(interface.replace("old", label))
        lib = tmp/(label + ".so")
        invoke(p, tmp/'cache', 'build', '-o', lib)
        fn = Bindings(ctypes.CDLL(str(lib)), 'cursor_api').bind('vive_step')
        assert getattr(fn(2, 2, ctypes.byref(pos)), "out_" + label) == 10

    # An internal caller can observe the edited word. Link the archived
    # worker using its published slots and object code.
    (p/'vive.toml').write_text(manifest)
    invoke(p, tmp/'cache', 'pack', '-o', tmp/'cursor.vpkg')
    caller = tmp/'caller'
    caller.mkdir()
    (caller/'vive.toml').write_text('[package]\nlanguage="1"\nname="app"\nversion="1"\n'
        '[dependencies]\ncursor={artifact="../cursor.vpkg"}\n'
        '[[exports]]\nprocedures="observe step"\n[native]\n'
        'value_roots=["vive_step"]\nsignatures="cursor_api"\n')
    (caller/'lib.vive').write_text("""pub import cursor.cursor (step)
pub fn observe(n:word):word
  pos:word := 9
  on fail return pos
  before := step(n, 2, edit pos)?
  return before + pos
""")
    lib = tmp/'caller.so'
    invoke(caller, tmp/'cache', 'build', '-o', lib)
    api = Bindings(ctypes.CDLL(str(lib)), 'cursor_api')
    observe = api.bind('vive_observe')
    for n, expected in [(2, 18), (3, 10)]:
        result = word()
        assert observe(n, ctypes.byref(result)) and result.value == expected
    step = api.bind('vive_step')
    pos = word(9)
    miss = step(3, 2, ctypes.byref(pos))
    assert (miss.ok, miss.refused, miss.out_old, miss.out_next, pos.value) == (False, True, 0, 10, 10)
    hit = step(2, 2, ctypes.byref(pos))
    assert (hit.ok, hit.refused, hit.out_old, hit.out_next) == (True, False, 10, 0)


def qualified_variant(tmp):
    p = tmp / 'choices'
    p.mkdir()
    (p/'vive.toml').write_text('[package]\nlanguage="1"\nname="choices"\nversion="1"\n'
        '[[module]]\nname="remote"\nsources=["remote.vive"]\n'
        '[[module]]\nname="client"\nsources=["client.vive"]\n')
    (p/'remote.vive').write_text("""pub domain N = 0..=9
pub variant Pick = Pick n:N | Fresh n:N derive copy forget
pub fn Fresh(n:N):N => 1
""")
    client = p/'client.vive'
    body = """import remote as r
pub fn run(n:r.N):r.N
  pick := r.Pick.Fresh(n)
  match pick
    Pick(_) => return 0
    Fresh(x) => return x + r.Fresh(x)?
"""
    client.write_text(body)
    cache = tmp/'choices-cache'
    assert invoke(p, cache, 'run', '--entry', 'client.run', '--inputs', '7')['result'] == 8
    for spelling, error in (
        ('remote.Pick.Fresh', "unexpected qualified name 'remote.Pick.Fresh'"),
        ('r.Pick', "unknown procedure 'r.Pick'"),
        ('r.Pick.Missing', "unknown r.Pick alternative 'Missing'"),
    ):
        client.write_text(body.replace('r.Pick.Fresh', spelling))
        invoke(p, cache, 'check', error=error)


def package_recursion(tmp):
    project = tmp / 'recursive'
    project.mkdir()
    (project / 'vive.toml').write_text("""[package]
language="1"
name="counts"
version="1"
[[module]]
name="count"
interface="interface.vive"
sources=["step.vive", "count.vive"]
[exports]
"count.countdown"="vive_count"
""")
    (project / 'interface.vive').write_text(
        'fn `step-down`(n:word):word\npub fn countdown(n:word):word\n')
    (project / 'step.vive').write_text('implements `step-down` in n result?\n  call countdown n result ?\n  return ok\nend\n')
    (project / 'count.vive').write_text(
        'implements `countdown`(`steps-left`)\n  if `steps-left` == 0 return 0\n'
        '  return `step-down`(`steps-left` - 1)? + 2\n')
    cache = tmp / 'count-cache'
    assert invoke(project, cache, 'run', '--entry', 'count.countdown', '--inputs', '13') == {
        'status': 'ok', 'result': 26}
    library = tmp / 'counts.so'
    invoke(project, cache, 'build', '-o', library)
    fn = ctypes.CDLL(str(library)).vive_count
    word = ctypes.c_uint64
    fn.argtypes = [word, ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    result = word(0)
    assert fn(13, ctypes.byref(result)) and result.value == 26


def package_shared_requirements(tmp):
    """Both implementation forms inherit the promises of their declaration."""
    project = tmp / 'parallel'
    project.mkdir()
    (project / 'vive.toml').write_text('[package]\nlanguage="1"\nname="parallel"\nversion="1"\n'
        '[[module]]\nname="workers"\ninterface="api.vive"\nsources=["body.vive"]\n')
    interface = project / 'api.vive'
    interface.write_text('pub fn run(x:word):word !{spawn}\n')
    body = project / 'body.vive'
    body.write_text(
        'pub signature Step(v:word) -> out:word\n'
        'fn idle()\n  return\n'
        'implements run in x y?\n  parallel idle | idle -> places places places places places\n'
        'places:\n  set y x\nsignature: return ok\nend\n')
    cache = tmp / 'parallel-cache'
    invoke(project, cache, 'check')
    interface.write_text(interface.read_text().replace(' !{spawn}', ''))
    invoke(project, cache, 'check', error='requires !{spawn}')

    interface.write_text('pub fn run cold [deadlock_free](id:word)\n')
    for worker in ('implements run(x)\n  invoke acquire(x)?\n',
                   'implements run in x\n  call acquire x ?\n  return ok\nend\n'):
        body.write_text('extern c threadsafe fn acquire(id:word) = lock effect lock.acquire@id\n' + worker)
        invoke(project, cache, 'check', error='worker returns while holding a lock')

    interface.write_text('namespace api\n  pub fn run [wrapping](val n:word) -> next:word\n')
    body.write_text('fn api_step(v:word):word => 2\nnamespace lane\n'
                    '  places k:word\n  signature Step(v:word=1) -> out:word\n'
                    '  fn step(v:word):word => v\n  implements api_run(x)\n'
                    '    f := fn:Step => step(v)?\n    let k\n    k = f()?\n    return x + k\n')
    result = invoke(project, cache, 'run', '--entry', 'workers.api_run', '--inputs', str(2**64 - 1))
    assert result == {'status': 'ok', 'result': 0}, result


def package_framed_peer(tmp):
    """Resolve a framed call in its local module before assigning package link names."""
    project = tmp / 'physical'
    project.mkdir()
    (project / 'vive.toml').write_text('[package]\nlanguage="1"\nname="physical"\nversion="1"\n'
        '[[module]]\nname="math"\nsources=["math.vive"]\n[exports]\n"math.inc"="vive_inc"\n')
    (project / 'math.vive').write_text(
        'fn identity(x:word):word = core(result)\n'
        '  set result x\n  return ok\nend\n'
        'pub fn inc(x:word):word\n'
        '  return identity(x)? + 1\n')
    assert invoke(project, tmp/'physical-cache', 'run', '--entry', 'math.inc', '--inputs', '41') == {
        'status':'ok','result':42}


def package_generated_peer(tmp):
    project = tmp / 'generated'
    project.mkdir()
    (project/'vive.toml').write_text('[package]\nlanguage="1"\nname="neighbors"\nversion="1"\n'
        '[[module]]\nname="math"\nsources=["ops.vive"]\n'
        '[[module]]\nname="user"\nsources=["user.vive"]\n[exports]\n"user.score"="vive_score"\n')
    provider = project/'family.vive'
    provider.write_text("""arithmetic wrapping
pub static table Offsets
  left 1, right 7
pub family Pair(name, step, minimum)
  pub fn {name}_pair(x:word) -> first second:word
    first = x
    second = x + max(step, minimum)
pub family Series(prefix, offsets=[(first, 7)], minimum=1, delta=4)
  static for pos delta in offsets
    pub fn {prefix}_{pos}(x:word):word => x + max(delta, minimum)
  pub fn {prefix}_base(x:word):word => x + delta
""")
    (project/'ops.vive').write_text("""import family (Pair, Series, Offsets)
namespace lane
  static for side delta in [next 1, skip 2]
    /*
    instantiate Hidden()
    */
    static for pos step in Offsets
      instantiate Pair({side}_{pos}, step, delta)
    instantiate Series(side, Offsets, delta)
  instantiate Series(fixed)
""")
    user = project/'user.vive'
    user.write_text("""import math as m (lane_next_left_pair as left_pair, lane_next_left as left)
codes Keyword = import math implements
pub fn score(x:word) -> out:word
  /*
implements score in x out?
  */
  implements := Keyword::implements
  guard implements == 2
  a, b := left_pair(x)?
  first, second := m.lane_skip_left_pair(18446744073709551615)?
  guard left(x)? == b
  guard m.lane_skip_left(18446744073709551615)? == second
  guard m.lane_fixed_first(0)? == 7, m.lane_fixed_base(0)? == 4
  guard second == 1
  out = 10 *% a +% b
""")
    def score():
        return invoke(project, tmp/'neighbors-cache', 'run', '--entry', 'user.score', '--inputs', '3')

    assert score() == {'status': 'ok', 'result': 34}
    original = provider.read_text()
    provider.write_text(original.replace('left 1', 'left 2'))
    assert score() == {'status': 'ok', 'result': 35}
    provider.write_text(original)
    user.write_text(user.read_text().replace('lane_next_left', 'lane_skip_left'))
    assert score() == {'status': 'ok', 'result': 35}


def signed_domain_calls(tmp):
    """A checked nominal conversion accepts both intervals of sign-extended words."""
    p = tmp / 'signed'
    p.mkdir()
    (p / 'vive.toml').write_text('[package]\nlanguage="1"\nname="pair"\nversion="1"\n'
        '[[module]]\nname="units"\nsources=["units.vive"]\n'
        '[[module]]\nname="reader"\nsources=["body.vive"]\n')
    (p / 'units.vive').write_text("pub domain Item = -8..=7\npub fn id(x:Item):Item => x\n")
    body = p / 'body.vive'
    header = 'import units as m\npub fn send(x:word):m.Item\n'
    high = 2**64 - 8
    body.write_text(header + '  return m.id(x)?\n')
    invoke(p, tmp / 'cache', 'check', error='expected pair@1/units.Item, found word')
    body.write_text(header + '  return m.id(m.Item(i64.from_bits(x))?)?\n')
    for x, expected in ((7, 7), (8, None), (high - 1, None), (high, -8)):
        result = invoke(p, tmp / 'cache', 'run', '--entry', 'reader.send', '--inputs', str(x))
        assert result == {'status': 'err' if expected is None else 'ok', 'result': expected}


if __name__ == "__main__":
    run(renamed_edit, qualified_variant, package_recursion, package_shared_requirements, package_framed_peer, package_generated_peer,
        signed_domain_calls, signature_providers, provider_shapes, provider_aliases, callback_owner, template_delegates)
