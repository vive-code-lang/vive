"""Check fields, generic signatures and generated frame statements."""
import json
import subprocess

from caller import BIN, run, run_cases


def declared_properties(work):
    path = work / 'fields.vive'
    path.write_text("""places: word
record Pair len capacity paired spare:word
record Box left:Pair
fn obtain(take x:word) -> out:word
  out = move x
fn extend(edit b:Box)
  b.left.len = b.left.len +% b.left.capacity
fn project(take b:Box) -> out:word
  extend(edit b)?
  spare := obtain(move b.left.spare)?
  return b.left.len
pub fn entry(val n) -> out
  b := Box(Pair(n,2,3,9))
  return project(move b)?
""")
    run_cases(path, entry=[(13, 15), (2**64 - 1, 1)])

    provider = work / 'triples.vive'
    provider.write_text("""pub record Point<T> repr C align 8
  x y:T
  z:u32
  derive copy forget
signature Read<Self>(self:&Self) -> value:word
pub interface Coordinates
  fn sum_xy: Read
impl Coordinates for Point<word>
  sum_xy = add_xy
fn add_xy(p:&Point<word>) -> value:word => p.x +% p.y
""")
    path.write_text("""import triples (Coordinates, Point)
pub fn total(n:word) -> sum:word
  row:Point<word> := Point(n, 2, 1)
  return Coordinates.sum_xy(&row)? +% word(row.z)
""")
    run_cases(path, total=[(13, 16), (2**64 - 1, 2)])

    provider.write_text("""pub opaque mobile record Point<T>
  read x read y:T
  z:word
  derive copy forget
pub fn pack(n:word) -> out:Point<word> => Point(n, 2, 0, 1)
""")
    client = """import triples (Point, pack)
pub fn read_pair(n:word) -> out:word
  row := pack(n)?
  let rows:Point<word>[1]
  array.fill rows row
  return row.x +% rows[0].x +% row.read +% row.y
"""
    path.write_text(client)
    run_cases(path, read_pair=[(13, 28)])
    for source in (client.replace('row.y', 'row.z'),
                   client.replace('rows[0].x', 'rows[0].z'),
                   client.replace('  return row.x', '  rows[0].x = 3\n  return row.x')):
        path.write_text(source)
        hidden = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
        assert hidden.returncode, source
        if 'row.z' in source:
            assert 'private' in hidden.stderr + hidden.stdout

    provider.write_text("""pub opaque mobile record Point<T> read x read y:T z:word derive copy forget
pub fn pack(n:word) -> out:Point<word> => Point(n, 2, 0, 1)
""")
    path.write_text(client.replace('read_pair', 'read_index'))
    run_cases(path, read_index=[(13, 28)])


def input_defaults(work):
    source = work / 'stride.vive'
    source.write_text("""signature Input(x:word, step:word=7)
fn span(..Input, stride:word=2) -> key:word, at width:word => 0, x +% stride, step
pub fn measure(x:word):word
  code start size := span(x)?
  return code +% start +% size
""")
    run_cases(source, measure=[(0, 9), (2**64 - 1, 8)])


def named_families(work):
    source = work / 'families.vive'
    source.write_text("""signature Value<T>(x:T)
fn echo<T>(..Value):T => x
signature Relay<T>(x:T):T
fn forward cold: Relay => echo(x)?
pub fn probe(n:word):word => forward(n)?
""")
    run_cases(source, probe=[(1, 1), (2**64 - 1, 2**64 - 1)])

    provider = work / 'templates.vive'
    provider.write_text("""pub family Shift(
  output, amount
)
  pub fn output(import:word):word
    return (
  import +% (0
| /* ))
  )) */
amount))
pub fragment Finish(
  syntax value
)
  return value
""")
    source.write_text("""import "templates.vive" (Shift, Finish)
instantiate Shift(
shifted, (1 +% # (
  2)
)
pub fn keep(x:word):word
  expand Finish(shifted(x)?)
""")
    templates = json.loads(subprocess.check_output([BIN/'surfaceCompiler', 'signature', provider]))['templates']
    assert {t['name']: t['declaration']['line'] for t in templates} == {'Shift': 1, 'Finish': 10}
    run_cases(source, keep=[(7, 10), (2**64 - 1, 2)])
    report = json.loads(subprocess.check_output([BIN/'vive', 'coverage', source, 'shifted']))
    entry, = report['exports']
    assert entry['location'] == f'{provider.resolve()}:4'
    assert entry['proofs']['sourceProgram']['status'] == 'proved'

    source.write_text("""codes Steps = two=2
static for (worker, # )
amount) in Steps
  fn worker(x:word):word => x +% amount
namespace
  static for (name,
offset) in [
    (keep, 1)
  ]
    pub fn name(x:word):word => two(x +% offset)?
""")
    run_cases(source, keep=[(7, 10), (2**64 - 1, 2)])


def embedded_markers(work):
    source = work / 'markers.vive'
    source.write_text('pub/* Unfinished\nimport "missing.vive"\n')
    rejected = subprocess.run([BIN/'vive', 'check', source], text=True, capture_output=True)
    assert rejected.returncode == 1 and "markers.vive:1:4: S_SYNTAX: unterminated block comment" in rejected.stderr, rejected.stderr
    source.write_text("""// Comments apply to declarations as well as their bodies.
pub/* α */fn value(end:word):word
  return end +% ("/*(".len
-% b"//(".len # )
)

pub proc physical in val end:word result?:word ok = result err = // an empty refusal
  set/* words */result end # // /*
  return ok
end

fn join(a b:word):word => a -% b
pub fn operands(import:word):word
  places := import
  codes := import
  return join(
places codes
)? +% join(
codes import
)? +% (
import
)

fragment Complete(syntax x)
  return x

pub fn generated(end:word):word
  /* Hide these lines from import, template and header discovery.
import "missing.vive"
  expand Missing()
fragment Bad
fn broken
  */
  expand Complete(end)

fn adjust(edit x:word)
/* The closing row also contains a live update.
fn adjust(garbage)
import "missing.vive"
  */ x +%= 3

pub fn inferred(x:word):word
  n := x
  adjust(edit n)?
  return n
""")
    snapshot = json.loads(subprocess.check_output([BIN/'declarations', '--sources', source]))
    assert dict(snapshot['sources'])[str(source.resolve())] == source.read_text()
    identity = [(7, 7), (2**64 - 1, 2**64 - 1)]
    run_cases(source, value=identity, physical=identity, operands=identity, generated=identity,
              inferred=[(4, 7), (2**64 - 1, 2)])
    report = json.loads(subprocess.check_output([BIN/'vive', 'coverage', source, 'generated']))
    proof = report['exports'][0]['proofs']['sourceProgram']
    assert proof['status'] == 'proved', proof['firstUnsupported']


def generated_exchange(work):
    source = work / 'exchange.vive'
    source.write_text("""record Group stamp:word derive forget
fn mark(edit groups:buffer<Group>, x:word)
  groups[0].stamp = x

pub fn stamped(x:word) -> result:word
  let groups:buffer<Group>
  buffer.init(groups,1)?
  on fail drop(groups)
  row := Group(0)
  buffer.put(groups,row)?
  mark(edit groups,x)?
  result = groups[0].stamp
  drop groups
""")
    run_cases(source, stamped=[(7, 7), (2**64 - 1, 2**64 - 1)])


if __name__ == '__main__':
    run(declared_properties, input_defaults, named_families, embedded_markers, generated_exchange)
