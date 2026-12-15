"""Lexical observation duties and independently fallible, joined launches."""
from pathlib import Path
import json
import os
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
CORE = Path(os.environ.get('VIVE_CORE', ROOT / 'core'))
VIVE = CORE / '.lake/build/bin/vive'
CASES = ROOT / 'surface/tests/concurrency/scopes'
SOURCE = (CASES / 'source.vive').read_text()


class ScopedTasks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name)
        self.program = self.path / 'workers.vive'

    def reject(self, source, reason):
        self.program.write_text(source)
        r = subprocess.run([VIVE, 'check', self.program], capture_output=True, text=True)
        self.assertEqual(r.returncode, 1, r)
        self.assertIn(reason, r.stderr)

    def result(self, *args):
        return json.loads(subprocess.check_output([VIVE, 'run', self.program, 'run', *map(str, args)]))

    def test_branches_and_repeated_scopes_reuse_only_joined_values(self):
        self.program.write_text("""fn selectDigit(n:word) -> first second:word
  return n,1
pub fn run(n:word):word !{spawn}
  total := 0
  for i in 0..n
    scope
      a := spawn selectDigit(i)?
      x,y := await a
      if i == 0
        total = x
      else
        total = total + x
      total = total + y
      continue
  scope
    a := spawn selectDigit(total)?
    x,y := await a
    if x == 0
      return 99
    return x
""")
        for n, expected in ((0, 99), (3, 6)):
            self.assertEqual(self.result(n), {'status': 'ok', 'result': expected})

    def test_capture_precedes_later_operand_edit(self):
        self.program.write_text("""fn tick(edit n:word):word
  n++
  return n
fn len(x:bytes):word
  return x.len
fn value(n:word):word
  return n
pub fn run():word !{spawn}
  data := "abcdefgh"
  pos := 2
  scope
    a := spawn len(data[..pos])?
    b := foreground value(tick(edit pos)?)?
    return (await a) *% 10 +% b
""")
        self.assertEqual(self.result(), {'status': 'ok', 'result': 23})

    def test_edit_between_windows_invalidates_a_converted_cut(self):
        self.program.write_text("""domain Cut = 0..=9
fn next(edit n:Cut):word
  n = n + 1
  return 0
fn size(data:bytes offset:word):word
  return data.len + offset
pub fn run():word !{spawn}
  data := "abcdefgh"
  pos := Cut(2)
  scope
    a := spawn size(data[..pos], next(edit pos)?)?
    b := foreground size(data[..pos], 0)?
    return (await a) *% 10 +% b
""")
        self.assertEqual(self.result(), {'status': 'ok', 'result': 23})

    def test_observations_follow_lexical_scope_and_control_flow(self):
        for old, new, reason in (
            ('h := await hundreds', 'h := hundreds +% (await hundreds)',
             ":18:10: S_SYNTAX: use 'await hundreds'"),
            ('h := await hundreds', 'h := move hundreds', 'await hundreds'),
            ('u := await units', 'u := await hundreds', "'await hundreds' has no live observation"),
            ('        await units', '', "Use 'await units'"),
            ('h := await hundreds', 'if a == 0\n      await units\n    h := await hundreds', "Only some paths use 'await units'"),
            ('h := await hundreds', 'while a == 0\n      await units\n    h := await hundreds', "Only some paths use 'await units'"),
            ('h := await hundreds', 'x := a == 0 && (await units) == 0\n    h := await hundreds', "Only some paths use 'await units'"),
            ('u := await units', 'units := 4\n        u := await units', 'not a task observation'),
        ):
            with self.subTest(new=new):
                self.reject(SOURCE.replace(old, new), reason)

    def test_launches_join_even_after_later_denial_or_worker_refusal(self):
        rows = [
            # Refuse the nth launch, then supply the four digits.
            ((0, 1, 2, 3, 4), 'LLLJJJ 1 0 4321'),
            ((0, 1, 0, 3, 4), 'LLLJJJ 1 1 0'),
            ((0, 1, 0, 3, 10), 'LLLJJJ 0 99 99'),
            ((1, 10, 2, 3, 4), 'X 1 1 0'),
            ((2, 1, 10, 3, 4), 'LXJ 1 1 0'),
            ((3, 1, 2, 10, 10), 'LLXJJ 1 1 0'),
            ((3, 1, 10, 3, 4), 'LLXJJ 0 99 99'),
            ((2, 10, 2, 3, 4), 'LXJ 0 99 99'),
        ]
        self.native(SOURCE, rows)

    def test_private_inputs_settle_on_preparation_and_dispatch_failures(self):
        self.native((CASES / 'inputs.vive').read_text(), [
            ((0, 1, 2, 3, 4), 'LLLJJJ 1 0 10'),
            ((0, 1, 2, 3, 10), '0 99 99'),
            ((2, 1, 2, 3, 4), 'LXJ 1 1 0'),
            ((2, 0, 2, 3, 4), 'LXJ 0 99 99'),
        ])

    def test_partitioned_children_keep_only_started_writes(self):
        source = (CASES / 'partition.vive').read_text()
        jobs = [line for line in source.splitlines() if ':= spawn' in line]
        reverse = source.replace('\n'.join(jobs), '\n'.join(reversed(jobs)))
        for form, partial in ((source, '71220008'), (reverse, '70223338')):
            rows = [
                ((0, 1, 3), 'LLLJJJ 71223338 1 0 123'),
                ((3, 1, 3), f'LLXJJ {partial} 1 1 0'),
                ((1, 4, 3), '70000008 0 99 99'),
                ((0, 2, 2), 'LLLJJJ 71133338 1 0 204'),
            ]
            self.native(form, rows, '-DPARTITION')
        packed = source.replace('mutbytes', 'mutbytes<u16be>')
        alias = ('type Part = mutbytes<u16be>\n'
                 'fn tint(edit part:Part n:word):word => paint(edit part,n)?\n')
        for form in (packed, alias + packed.replace('middle := spawn paint', 'middle := spawn tint')):
            self.native(form, [((0, 1, 2), 'LLLJJJ 70102038 1 0 111'),
                               ((3, 1, 2), 'LLXJJ 70102008 1 1 0'),
                               ((0, 1, 4), '70000008 0 99 99')], '-DPARTITION')
        readers = 'fn count(xs:bytes<u16be>):word => xs.len\n' + packed
        mixed = readers.replace('paint(edit data[..low],1)', 'count(data[..low])')
        self.native(mixed, [((0, 1, 2), 'LLLJJJ 70002038 1 0 111')], '-DPARTITION')
        shared = readers.replace('paint(edit data[low..high],2)', 'count(data[low..])')
        shared = shared.replace('paint(edit data[high..],3)', 'count(data[low..high])')
        self.native(shared, [((0, 1, 2), 'LLLJJJ 70100008 1 0 121'),
                             ((0, 1, 4), '70000008 0 99 99')], '-DPARTITION')
        bounded = 'pub domain Cut = 0..=63\n' + source.replace('low high:word', 'low high:Cut')
        self.native(bounded, [((0, 1, 3), 'LLLJJJ 71223338 1 0 123')], '-DPARTITION')
        trailing = source.replace('[low..high]', '[low..]').replace('[high..]', '[..0]')
        self.native(trailing, [((0, 1, 3), 'LLLJJJ 71222228 1 0 150')], '-DPARTITION')
        self.reject(source.replace('edit data[..low]', 'data[..low]'), "Prefix the window with 'edit'")
        overlap = source.replace('[low..high]', '[low..]')
        self.native(overlap, [((0, 1, 3), '70000008 0 99 99')], '-DPARTITION')

    def test_readers_share_cuts_before_a_foreground_edit(self):
        source = (CASES / 'readers.vive').read_text()
        self.native(source, [
            ((0, 1, 2), 'LLLLJJJJ 70000038 1 0 11111'),
            ((0, 0, 2), 'LLLLJJJJ 70000038 1 0 221'),
            ((4, 1, 2), 'LLLXJJJ 70000008 1 1 0'),
        ], '-DPARTITION')
        spill = source.replace('fourth := spawn count(data[low..high])',
                               'fourth := spawn count(data[low..])')
        self.native(spill, [((0, 1, 2), '70000008 0 99 99')], '-DPARTITION')

    def test_writer_launches_between_readers_at_the_same_cut(self):
        source = (CASES / 'readers.vive').read_text().replace(
            'fourth := spawn count(data[low..high])?\n    rest := foreground paint(edit data[high..])?',
            'writer := spawn paint(edit data[high..])?\n    fourth := spawn count(data[low,1])?\n    rest := await writer')
        self.native(source, [
            ((0, 0, 2), 'LLLLLJJJJJ 70000038 1 0 211'),
            ((5, 1, 2), 'LLLLXJJJJ 70000038 1 1 0'),
            ((0, 2, 2), '70000008 0 99 99'),
        ], '-DPARTITION')

    def test_partial_partition_starts_at_the_written_end(self):
        self.native((CASES / 'partial.vive').read_text(), [
            ((0, 1, 2), 'LLJJ 70002038 1 0 11'),
            ((2, 1, 2), 'LXJ 70000038 1 1 0'),
            ((1, 3, 2), '70000008 0 99 99'),
        ], '-DPARTITION')

    def test_last_two_cuts_can_run_out_of_address_order(self):
        source = (CASES / 'partition.vive').read_text()
        source = source.replace('last := spawn paint(edit data[high..],3)?',
                                'endPart := spawn paint(edit data[5..],4)?\n'
                                '    last := spawn paint(edit data[high..5],3)?\n'
                                '    await endPart')
        self.native(source, [((0, 1, 3), 'LLLLJJJJ 71223348 1 0 122'),
                             ((4, 1, 3), 'LLLXJJJ 71220048 1 1 0')], '-DPARTITION')

    def test_lone_child_transfers_a_mandatory_result(self):
        source = """mobile resource Handle serial:word
fn issue(src:bytes):Handle
  return Handle(src[1])
pub fn run(src:bytes) -> tag value:word !{spawn}
  scope
    child := spawn issue(src)?
    handle := await child
    unpack handle n
    return 0,n
  else
    return 1,0
"""
        self.native(source, [((0,), 'LJ 1 0 7'), ((1,), 'X 1 1 0')], '-DREADERS=uint8_t')
        peer = source.replace('    handle :=', '    other := foreground issue(src)?\n    unpack other m\n    handle :=')
        self.reject(peer, 'no implicit disposer')

    def test_instantiated_result_types_follow_each_observation(self):
        source = """record Pair lo:word hi:u8 derive copy forget
fn same<T>(x:T):T
  return x
pub fn run(n d:word) -> tag value high:word !{spawn}
  scope
    a := spawn same(n)?
    b := spawn same(u8(d)?)?
    pair := Pair(await a, await b)
    return 0,pair.lo,word(pair.hi)
  else
    return 1,0,0
"""
        self.native(source, [((0,), 'LLJJ 7 1 0 42'), ((2,), 'LXJ 0 1 1 0')], '-DPAIR')
        self.reject(source.replace('Pair(await a, await b)', 'Pair(await b, await a)'), 'expects u8')

    def test_imported_workers_receive_private_nominal_values(self):
        worker = self.path / 'events_worker.vive'
        worker.write_text((CASES / worker.name).read_text())
        source = (CASES / 'events.vive').read_text()
        self.native(source, [
            ((1, 0, 7, 3, 4), '1 2 7'),        # early return with refusal armed
            ((0, 1, 2, 3, 4), 'LJ 1 0 673'),   # two private edits and the saved input
            ((0, 1, 2, 3, 0), 'LJ 1 0 603'),   # returned Skip
            ((0, 1, 2, 3, 99), 'LJ 0 99 99'),  # worker refusal
        ])
        worker.write_text(worker.read_text().replace('+= delta', '+= delta + delta'))
        self.assertEqual(self.result(1, 2, 3, 4), {'status': 'ok', 'result': [0, 1013]})

        self.reject(source.replace(' !{spawn}', ''), '!{spawn}')
        self.reject(source.replace('    Skip => return 0', ''),
                    f"{self.program.name}:5:3: S_SYNTAX: missing Event arm 'Skip'")
        wrong = source.replace('fn score', 'record Wrong first:word last:u8 derive copy forget\nfn score')
        self.reject(wrong.replace('Next(Row(', 'Next(Wrong('), 'Wrong')

    def test_three_readers_share_an_incoming_view(self):
        source = """fn read(data:span i:word):word
  return data[i]

pub fn run(data:span) -> tag value:word !{spawn}
  scope
    a := spawn read(data,0)?
    b := spawn read(data,1)?
    c := spawn read(data,2)?
    x := await a
    y := await b
    z := await c
    return 0, 100*x + 10*y + z
  else
    return 1,0
"""
        for view, element in (('bytes', 'uint8_t'), ('span', 'uint64_t'),
                              ('view<word>', 'uint64_t'), ('word[]', 'uint64_t')):
            self.native(source.replace('span', view), [((0,), 'LLLJJJ 1 0 173'), ((3,), 'LLXJJ 1 1 0')],
                        '-DREADERS=' + element)

    def native(self, source, rows, *options):
        self.program.write_text(source)
        code = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                        self.program, 'run', 'vive_run'])
        (self.path / 'workers.c').write_bytes(code)
        host = self.path / 'host'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-pthread', *options,
                        '-I', CORE / 'runtime', '-I', self.path, CASES / 'host.c',
                        '-o', host], check=True)
        for inputs, expected in rows:
            with self.subTest(inputs=inputs):
                got = subprocess.check_output([host, *map(str, inputs)], text=True)
                self.assertEqual(got.strip(), expected)
