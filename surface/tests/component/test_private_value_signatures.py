"""Private expression results keep their type, effects and duties at every call."""
from ctypes import c_bool as Bool, c_uint64 as Word
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, Frame, check_calls, check_native, load_frame_image
from core.tests.integration.scalar_cases import CORE, Probe, check_probes

BIN = CORE / '.lake/build/bin'
EXAMPLE = CORE.parent / 'surface/spec/examples/private-value-returns.vive'

LAZY = """pub domain Digit = 0..=9
record Box value:Digit derive copy forget
variant Choice = Missing | Have row:Box derive copy forget

pub fn run(flag:bool, d:Digit):Digit
  match select(flag, d)?
    Missing => return 0
    Have(x) => return x.value
fn select(flag:bool, d:Digit):Choice => pick(flag, d)?
fn pick(flag:bool, d:Digit) => if flag then Choice.Have(box(d)?) else Choice.Missing()
fn box(d:Digit) => Box(Digit(9 / word(d)))

fn second(data:bytes) => Digit(data[1])
fn put(edit data:mutbytes, n:Digit):Digit
  data[0] = word(n)
  return second(data)?
pub fn edit_one(edit data:mutbytes, n:Digit):Digit => put(edit data, n)?
"""

OWNERS = """import std.vector as v
import std.deque as d

record Counts n m:word derive copy forget
places vec:&v.Vector<word> queue:&d.Deque<word>

fn query(vec queue) => Counts(v.capacity(vec)?, d.capacity(queue)?)
fn consume(take xs:v.Vector<word>) => finish(move xs)?

fn finish(take xs:v.Vector<word>):bool
  drop xs
  return true

pub fn run():word
  using xs := v.init<word>(4)?
  using ys := d.init<word>(1)?
  counts := query(&xs, &ys)?
  return counts.n

pub fn used():bool
  xs := v.init<word>(1)?
  return consume(move xs)?
"""

TAGS = """import std.option (Option)
pub domain Digit = 0..=9
variant Light = Hit n:Digit derive copy forget
variant Dark = Hit n:Digit derive copy forget
fn Hit(n:Digit):Digit => 0
fn relay(n:Digit) => Dark.Hit(n)
pub fn dark(n:Digit):Digit
  match relay(n)?
    Hit(x) => return x
type Maybe = Option<Digit>
fn choose(n:Digit) => if n == 0 then Maybe.None() else Option.Some<Digit>(n)
pub fn some(n:Digit):Digit
  match choose(n)?
    Some(x) => return x
    None => return 9
"""


class PrivateValueSignatures(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def source(self, text):
        path = self.root / 'case.vive'
        path.write_text(text)
        return path

    def refuses(self, text, reason):
        run = subprocess.run([BIN / 'vive', 'check', self.source(text)], capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        self.assertIn(reason, run.stderr)

    def test_inferred_pair_and_result_compile_like_explicit_signatures(self):
        explicit = EXAMPLE.read_text().replace('pair(a b:Digit) =>', 'pair(a b:Digit):Pair =>')
        explicit = explicit.replace('choose(p:Pair) =>', 'choose(p:Pair):Result<Digit,Digit> =>')

        def emit(path):
            return subprocess.check_output([BIN / 'nativeC', 'export', path, 'digit', 'vive_digit'])

        self.assertEqual(emit(EXAMPLE), emit(self.source(explicit)))
        check_probes(EXAMPLE, [Probe('digit', [Word, Word], Word, [(3, 8, 8), (3, 0, 3)])])

    def test_only_the_selected_payload_runs(self):
        cases = [(False, 0, 0), (True, 3, 3), (True, 0, None)]
        check_probes(self.source(LAZY), [Probe('run', [Bool, Word], Word, cases)])

    def test_earlier_edit_survives_bounds_and_domain_failures(self):
        rows = [(b'\x08\x02', 2), (b'\x08', None), (b'\x08\xff', None)]
        frames = [Frame('edit_one', (), data, (3,), n is not None, b'\x03' + data[1:], n)
                  for data, n in rows]
        path = self.source(LAZY)
        check_calls(path, [Call(f.name, ('hex:' + f.dst.hex(), 3), f.result, f.after) for f in frames], CORE)
        image = load_frame_image(CORE, os.environ.get('CC', 'clang'), self.root, path, frames, 'vive_', ['-O2'])
        check_native(image, 'vive_', frames)
        self.refuses(LAZY.replace('second(data:bytes)', 'second(data)'), "missing type for 'data'")

    def test_grouped_borrows_and_taken_owners_remain_distinct(self):
        check_probes(self.source(OWNERS), [Probe('run', [], Word, [(4,)]), Probe('used', [], Bool, [(True,)])])
        self.refuses(OWNERS.replace('query(&xs, &ys)', 'query(&ys, &xs)'), 'expected ref<d.Deque<word>>')
        self.refuses(OWNERS.replace('  drop xs\n', ''), "'xs' must be vacant")

    def test_qualified_tags_determine_local_and_imported_results(self):
        check_probes(self.source(TAGS), [Probe('dark', [Word], Word, [(7, 7)]),
                                         Probe('some', [Word], Word, [(0, 9), (5, 5)])])
        self.refuses(TAGS.replace('relay(n:Digit) =>', 'relay(n:Digit):Light =>'), 'requires Dark')
        self.refuses(TAGS.replace('Dark.Hit(n)', 'if n > 0 then Dark.Hit(n) else Light.Hit(n)'), 'requires Light')

    def test_tag_and_helper_keep_their_meaning_in_either_declaration_order(self):
        prefix = """import std.vector as v
variant Offer = Fresh n:word | Empty derive copy forget
fn Fresh(n:word):v.Vector<word> => v.init<word>(n)?
pub fn capacity(n:word):word
  using xs := Fresh(n)?
  return v.capacity(&xs)?
"""
        caller = """pub fn run(n:word):word
  match relay(n)?
    Fresh(x) => return x
    Empty => return 91
"""
        for helper in ('fn relay(n:word) => if n == 0 then Offer.Empty() else Offer.Fresh(n)\n',
                       'fn relay(n:word):Offer => if n == 0 then Empty() else .Fresh(n)\n'):
            for body in (caller + helper, helper + caller):
                check_probes(self.source(prefix + body), [
                    Probe('run', [Word], Word, [(0, 91), (3, 3)]),
                    Probe('capacity', [Word], Word, [(3, 3)])])

    def test_identical_layouts_do_not_unify_at_call_sites(self):
        self.refuses("""record Point x:word derive copy forget
record Sample x:word derive copy forget
fn read(p:Point) => p.x
pub fn run():word => read(Point(1))? + read(Sample(2))?
""", 'expected Point, found Sample')
