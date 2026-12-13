"""Follow a borrowed cursor through helpers, range scans and lexical cleanup."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
VIVE = ROOT / 'vive'
MODULES = ROOT / 'surface/tests/modules/composition'
HELPERS = (MODULES / 'deque_helpers.vive').read_text()
SCAN = """import std.owned_deque as d
import deque_view (Queue, step)

fn scan(edit q:Queue, first past:word) -> count front back:word
  using parent := &q
  using cursor := d.deque_range(parent, first, past)?
  n := d.deque_iter_len(parent, cursor)?
  if n == 0
    return 0,0,0
  value := step(parent, edit cursor)?
  item := d.deque_iter_next_back(parent, edit cursor)?
  return n, value, item

pub fn run(start:word) -> count first last more second third:word
  using q := d.deque_init<word>(4)?
  d.deque_push_back(edit q,7)?
  d.deque_push_back(edit q,8)?
  a,b,c := scan(edit q,start,2)?
  d.deque_push_back(edit q,9)?
  n,y,z := scan(edit q,1,3)?
  return a,b,c,n,y,z
"""


class AnchoredIteratorGates(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.source = Path(work.name) / 'client.vive'
        shutil.copy(MODULES / 'deque_view.vive', self.source.parent)

    def reject(self, source, reason):
        self.source.write_text(source)
        run = subprocess.run([VIVE, 'check', self.source], text=True, capture_output=True)
        self.assertEqual(run.returncode, 1, run)
        self.assertIn(reason, run.stderr)
        return run.stderr

    def observe(self, x, expected):
        row = json.loads(subprocess.check_output([VIVE, 'run', self.source, 'run', str(x)]))
        self.assertEqual(row, dict(status='ok' if expected is not None else 'err', result=expected))

    def test_range_scan_releases_parent_on_early_and_normal_return(self):
        self.source.write_text(SCAN)
        self.observe(0, [2,7,8,2,8,9])
        self.observe(2, [0,0,0,2,8,9])
        self.observe(3, None)

    def test_local_anchor_follows_the_visible_reference(self):
        source = """record Text size:word
opaque record Pos anchored Text index:word
fn at(root:&Text, p:Pos@root):word => root.size + p.index

pub fn run(x:word):word
  using text := Text(x)
  using root := &text
  place outer = root
  using root := &text
    using inner:Pos@root := Pos(1)
    pick:Pos@root := match x
      0 => Pos(2)
      _ => Pos(3)
    using pick
    return at(root, inner)? + at(root, pick)?
"""
        self.source.write_text(source)
        self.observe(0, 3)
        self.observe(1, 6)
        self.reject(source.replace('at(root,', 'at(outer,'), 'different view')

    def test_opened_positions_keep_their_declared_roles(self):
        source = """record Text size:word
opaque record Pos anchored Text index:word
opaque record Edge anchored Text point:Pos
opaque record Pair paired left right right:Edge left:Edge
fn peek(root:&Text, p:Pos@root):word => p.index
fn bump(root:&Text, edit p:Pos@root)
  p.index++

pub fn run(x:word):word
  using text := Text(x)
  using a := &text
  using b := &text
  first:Pos@a := Pos(3)
  last:Pos@b := Pos(x)
  l:Edge@a := Edge(move first)
  r:Edge@b := Edge(move last)
  using pair:Pair@a&b := Pair(move r, move l)
  with edit pair as rhs lhs
    with edit lhs as point
      bump(a, edit point)?
  return peek(a, pair.left.point)? + peek(b, pair.right.point)?
"""
        self.source.write_text(source)
        self.observe(8, 12)
        self.reject(source.replace('bump(a,', 'bump(b,'), 'different view')

    def test_live_cursor_protects_its_parent_and_cannot_be_copied(self):
        for operation, reason in [
            ('d.deque_push_back(edit q,9)?', "Finish using 'parent'"),
            ('drop q', "Finish using 'parent'"),
            ('drop parent', "Finish using 'cursor'"),
            ('copy := cursor', 'does not permit copying'),
            ('left := cursor.left', 'private to its module'),
        ]:
            with self.subTest(operation=operation):
                self.reject(SCAN.replace('  n :=', f'  {operation}\n  n :='), reason)

    def test_scoped_carrier_requires_its_declared_parent(self):
        imports = 'import deque_view (Queue, Iter)\nimport std.owned_deque as d\n'
        for declaration, reason in [
            ('record Keepsake item:Iter', 'cannot be stored'),
            ('pub fn escape(q:&Queue):Iter => d.deque_iter(q)?', 'must name its shared view'),
            ('pub fn forge(q:&Queue) -> it:Iter@q => Iter(1,2,3)', 'no visible product fields'),
            ('domain Key = word\npub fn wrong(q:&d.Deque<Key>, edit it:Iter@q):word => 0',
             'needs ref<d.Deque<word>>'),
        ]:
            with self.subTest(declaration=declaration):
                self.reject(imports + declaration + '\n', reason)

    def test_helpers_keep_two_independent_cursors_on_one_view(self):
        self.source.write_text(HELPERS)
        data = subprocess.check_output([VIVE, 'signature', self.source, '--entry', 'read'])
        signature, = json.loads(data)['signatures']
        self.assertEqual([p['type'] for p in signature['parameters'][2:]], ['Iter@q', 'Iter@q'])
        for x, expected in [(1,124), (5,0), (2**64-1,None)]:
            self.observe(x, expected)
        for old, new, reason in [
            ('read(q,spare', 'read(spare,q', 'different view'),
            ('step(q,edit b)', 'step(other,edit b)', 'different view'),
            ('b:Iter@q', 'b:Iter', 'must name its shared view'),
            ('edit b:Iter', 'b:Iter', "'b' is read-only"),
            ('edit outer,edit inner', 'edit outer,edit outer', 'duplicate slot'),
        ]:
            with self.subTest(new=new):
                self.reject(HELPERS.replace(old, new), reason)

    def test_physical_call_cannot_reuse_a_dropped_cursor(self):
        core = """import std.owned_deque (Deque, DequeIter, deque_iter_next)
pub proc next in q:ref<Deque<word>> pos:DequeIter<word>@q out?:ref<word>@q ok = out err =
  call deque_iter_next q pos out ?
  return ok
end
"""
        self.source.write_text(core)
        subprocess.check_output([VIVE, 'check', self.source])
        self.reject(core.replace('  call ', '  drop pos\n  call '), "'pos' is not definitely live")

    def test_missing_disposer_points_to_the_imported_provider(self):
        provider = self.source.with_name('deque_view.vive')
        source = provider.read_text() + '\npub fn discard(take q:Queue)\n  d.missing_drop(move q)?\n'
        provider.write_text(source)
        message = self.reject(SCAN, 'missing_drop')
        self.assertIn(f'{provider.name}:{len(source.splitlines())}:', message)


if __name__ == '__main__':
    unittest.main()
