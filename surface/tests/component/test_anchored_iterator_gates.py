"""Lexical gates for the anchored deque-iterator role family.

The qualified histories in tests/stdlib/deque-iter admit the happy paths, but
their refusal findings exist only as one-line probes in QUALIFIED.md. This
suite keeps every gate as a maintained fixture: each refusal is a real client
(or facade) load through the native frontend with its exact diagnostic code
and message, and each admission control composes the same family end to end.
"""
import ctypes as ct
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, request
from surface.tools.json_wire import encode

ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT/'core/.lake/build/bin'
CORE = ROOT/'core/std/deque_into_iter.vive'
FACADE = ROOT/'surface/std/deque.vive'

# The shared client: one owned deque, one acquisition arm, and the lexical
# close restoring full parent access. Slots customize the pushes before the
# arm, the arm body, the post-close parent edit and an optional helper.
CLIENT = '''module gate_client;
import std.deque as d;
{helper}pub run()->d.Count {{
  match d.init(4) {{
    Err(_) => {{ return 0; }}
    Ok(deq) => {{
      match d.push_back(deq,7) {{ Err(_) => {{ closed:=d.release(deq); return 0; }} Ok(_) => {{}} }}
      match d.push_back(deq,8) {{ Err(_) => {{ closed:=d.release(deq); return 0; }} Ok(_) => {{}} }}
{pre}      total:d.Count:=0;
      bad:d.Count:=0;
{arm}
      if bad!=0 {{ closed:=d.release(deq); return 0; }}
{after}      closed:=d.release(deq);
      return total;
    }}
  }}
}}
'''

ARM = '''      match d.iter(deq) {
        Err(_) => { bad=1; }
        Ok(it) => {
          match d.iter_len(deq,it) { Err(_) => { bad=1; } Ok(n) => { total=total+n; } }
          match d.iter_next(deq,it) { Err(_) => { bad=1; } Ok(v) => { if v!=7 {bad=1;} total=total+1; } }
          match d.iter_next(deq,it) { Err(_) => { bad=1; } Ok(v) => { if v!=8 {bad=1;} total=total+1; } }
        }
      }
'''

RANGE_ARM = '''      match d.range(deq,1,3) {
        Err(_) => { bad=1; }
        Ok(it) => {
          match d.iter_len(deq,it) { Err(_) => { bad=1; } Ok(n) => { total=total+n; } }
          match d.iter_next(deq,it) { Err(_) => { bad=1; } Ok(v) => { if v!=8 {bad=1;} total=total+1; } }
          match d.iter_next_back(deq,it) { Err(_) => { bad=1; } Ok(v) => { if v!=9 {bad=1;} total=total+1; } }
        }
      }
'''

NESTED_ARM = '''      match d.iter(deq) {
        Err(_) => { bad=1; }
        Ok(outer) => {
          match d.iter(deq) {
            Err(_) => { bad=1; }
            Ok(inner) => {
              match d.iter_next(deq,outer) { Err(_) => { bad=1; } Ok(v) => { if v!=7 {bad=1;} total=total+1; } }
              match d.iter_next_back(deq,inner) { Err(_) => { bad=1; } Ok(v) => { if v!=8 {bad=1;} total=total+1; } }
              match d.iter_len(deq,outer) { Err(_) => { bad=1; } Ok(n) => { total=total+n; } }
            }
          }
        }
      }
'''

# The wrong-instance and origin-mismatch controls need two live deques.
TWO_DEQUES = '''module gate_client;
import std.deque as d;
pub run()->d.Count {
  match d.init(4) {
    Err(_) => { return 0; }
    Ok(a) => {
      match d.init(4) {
        Err(_) => { closed:=d.release(a); return 0; }
        Ok(b) => {
          bad:d.Count:=0;
{acquire}
          closed:=d.release(a);
          gone:=d.release(b);
          return bad;
        }
      }
    }
  }
}
'''

WRONG_INSTANCE_ARM = '''          match d.iter(a) {
            Err(_) => { bad=1; }
            Ok(it) => {
              match d.iter_next(b,it) { Err(_) => {} Ok(_) => { bad=1; } }
            }
          }
'''

# Gate 4: a second Deque-like facade module over the same Core carrier. The
# two Source parents are nominal siblings, so neither parent nor role may be
# substituted across them.
SHADOW_CLIENT = '''module gate_client;
import std.deque as one;
import std.deque2 as two;
pub run()->one.Count {
  match one.init(4) {
    Err(_) => { return 0; }
    Ok(a) => {
      match two.init(4) {
        Err(_) => { closed:=one.release(a); return 0; }
        Ok(b) => {
          bad:one.Count:=0;
          match two.iter(b) {
            Err(_) => { bad=1; }
            Ok(it) => {
              match one.iter_next(b,it) { Err(_) => {} Ok(_) => { bad=1; } }
            }
          }
          closed:=one.release(a);
          gone:=two.release(b);
          return bad;
        }
      }
    }
  }
}
'''

# A helper cannot borrow an iterator without the owning view.
HELPER_CLIENT = '''module gate_client;
import std.deque as d;
pub domain Tally=0..18446744073709551615;
sneak(view it:d.Iter)->Tally { return 0; }
pub run()->d.Count {
  match d.init(4) {
    Err(_) => { return 0; }
    Ok(deq) => {
      match d.push_back(deq,7) { Err(_) => { closed:=d.release(deq); return 0; } Ok(_) => {} }
      total:d.Count:=0;
      bad:d.Count:=0;
      match d.iter(deq) {
        Err(_) => { bad=1; }
        Ok(it) => {
          tally:Tally := sneak(it);
        }
      }
      if bad!=0 { closed:=d.release(deq); return 0; }
      closed:=d.release(deq);
      return total;
    }
  }
}
'''

# Gate 3b: a record field must not hold the resident.
KEEPSAKE_CLIENT = '''module gate_client;
import std.deque as d;
record Keepsake { kept:d.Iter; }
pub run()->d.Count {
  match d.init(4) {
    Err(_) => { return 0; }
    Ok(deq) => {
      match d.push_back(deq,7) { Err(_) => { closed:=d.release(deq); return 0; } Ok(_) => {} }
      total:d.Count:=0;
      bad:d.Count:=0;
      match d.iter(deq) {
        Err(_) => { bad=1; }
        Ok(it) => {
          keepsake:Keepsake := Keepsake(it);
        }
      }
      if bad!=0 { closed:=d.release(deq); return 0; }
      closed:=d.release(deq);
      return total;
    }
  }
}
'''

# Gate 10: an innocent client still surfaces the facade's own raw-role refusal.
INNOCENT_CLIENT = '''module gate_client;
import std.deque as d;
pub run()->d.Count {
  match d.init(4) {
    Err(_) => { return 0; }
    Ok(deq) => {
      match d.push_back(deq,7) { Err(_) => { closed:=d.release(deq); return 0; } Ok(_) => {} }
      closed:=d.release(deq);
      return 0;
    }
  }
}
'''


class AnchoredIteratorGates(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory(prefix='vive-anchored-iterator-gates-')
        self.addClassCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root/'std').mkdir()
        shutil.copy2(FACADE, self.root/'std/deque.vive')
        self.provider = self.build_provider(self.root)

    def build_provider(self, directory):
        admission = subprocess.run([TOOLS/'vive', 'check', CORE],
                                   capture_output=True, text=True, timeout=120)
        self.assertEqual(admission.returncode, 0, admission.stdout + admission.stderr)
        snapshot = subprocess.run([TOOLS/'declarations', '--snapshot', CORE],
                                  capture_output=True, text=True, timeout=120)
        self.assertEqual(snapshot.returncode, 0, snapshot.stdout + snapshot.stderr)
        return Provider.for_source(CORE, json.loads(snapshot.stdout)['interface'],
                                   output_directory=directory)

    def variant(self, name, facade, member='deque.vive'):
        directory = self.root/name
        (directory/'std').mkdir(parents=True)
        (directory/'std'/member).write_text(facade)
        return directory

    def checked(self, source, directory=None, name='entry.vive'):
        directory = directory or self.root
        entry = directory/name
        entry.write_text(source)
        return load(entry, self.provider, source=source, source_profile='control')

    def refused(self, label, source, code, fragment, directory=None):
        with self.subTest(gate=label):
            with self.assertRaises(Diagnostic) as caught:
                self.checked(source, directory)
            self.assertEqual(caught.exception.code, code)
            self.assertIn(fragment, caught.exception.message)
            return caught.exception

    def test_source_refusals(self):
        # Gate 1: the iterator acquired from A must never step through B.
        self.refused('wrong-deque-instance',
                     TWO_DEQUES.replace('{acquire}', WRONG_INSTANCE_ARM),
                     'S_RESOURCE',
                     "iterator argument belongs to a different parent")
        # Gate 2: the resident cannot be rebound or read outside its projection.
        self.refused('rebound-iterator',
                     CLIENT.format(arm=ARM.replace('match d.iter_len(deq,it)',
                                                   'copy:=it; match d.iter_len(deq,it)'),
                                   pre='', after='', helper=''),
                     'S_RESOURCE',
                     'a resident cannot be copied or moved')
        self.refused('iterator-in-value-position',
                     CLIENT.format(arm=ARM.replace(
                         'match d.iter_len(deq,it)',
                         'match d.iter_len(deq,d.iter_next(deq,it))'),
                         pre='', after='', helper=''),
                     'S_RESOURCE',
                     'a retained owner argument must name its binding')
        # Gate 3: the role cannot escape through a return or a record field.
        self.refused('return-from-inside-arm',
                     CLIENT.format(arm=ARM.replace(
                         'match d.iter_len(deq,it) { Err(_) => { bad=1; } Ok(n) => { total=total+n; } }',
                         'if total==0 { return 3; } '
                         'match d.iter_len(deq,it) { Err(_) => { bad=1; } Ok(n) => { total=total+n; } }'),
                         pre='', after='', helper=''),
                     'S_RESOURCE',
                     'ordinary return must consume the live owner and retain exactly the borrowed inputs')
        self.refused('resident-in-record-field', KEEPSAKE_CLIENT,
                     'S_RESOURCE', 'resident roles cannot be stored in records')
        # Gate 4: a same-carrier parent from a second Deque-like facade module
        # is a different Source nominal; the roles are not interchangeable.
        shadow = self.variant('shadow', FACADE.read_text()
                              .replace('module std.deque;', 'module std.deque2;'),
                              member='deque2.vive')
        shutil.copy2(FACADE, shadow/'std/deque.vive')
        self.refused('shadowed-wrong-parent', SHADOW_CLIENT,
                     'S_TYPE',
                     'incompatible contracts std.deque2.Deque and std.deque.Deque',
                     directory=shadow)
        self.refused('missing-parent', HELPER_CLIENT, 'S_RESOURCE',
                     'an iterator needs its parent view')
        # Gate 6: the parent cannot be edited while its resident is live.
        self.refused('parent-edit-inside-arm',
                     CLIENT.format(arm=ARM.replace(
                         '          match d.iter_len(deq,it)',
                         '          match d.push_back(deq,9) { Err(_) => { bad=1; } Ok(_) => {} }\n'
                         '          match d.iter_len(deq,it)'),
                         pre='', after='', helper=''),
                     'S_RESOURCE',
                     'the parent cannot be edited or taken while its resident is live')
        # Gate 7: the parent cannot be taken while its resident is live.
        self.refused('parent-take-inside-arm',
                     CLIENT.format(arm=ARM.replace(
                         '          match d.iter_len(deq,it)',
                         '          gone:=d.release(deq);\n          match d.iter_len(deq,it)'),
                         pre='', after='', helper=''),
                     'S_RESOURCE',
                     'the parent cannot be edited or taken while its resident is live')
        # Gate 8: the acquisition requires a no-finalizer raw role.
        finalized = self.variant('finalized', FACADE.read_text().replace(
            'pub resource Iter;',
            'pub resource Iter using release_iter;\n'
            'pub release_iter(take it:Iter)->Result[Done,Done] = deque_drop[word];'))
        caught = self.refused('finalized-role-acquisition',
                              CLIENT.format(arm=ARM, pre='', after='', helper=''),
                              'S_LIBRARY',
                              'ordinary owners cannot carry a loan dependency',
                              directory=finalized)
        self.assertEqual(caught.token.source, 'std/deque.vive')
        # Gate 9: the anchored role has no value projection.
        self.refused('anchored-value-projection',
                     CLIENT.format(arm=ARM.replace(
                         '          match d.iter_len(deq,it)',
                         '          total = it.value;\n          match d.iter_len(deq,it)'),
                         pre='', after='', helper=''),
                     'S_RESOURCE', 'anchored residents have no value projection')
        # Gate 10: A public raw role needs an anchored acquisition. Check the
        # declaring site for both an absent producer and a word-only loan.
        facade = FACADE.read_text()
        raw = ''.join(line for line in facade.splitlines(True)
                      if not line.startswith(('pub iter(view', 'pub range(view')))
        word = facade.replace('resource DequeWord;', 'pub resource DequeWord;')
        for name, text in [('raw', raw), ('unanchored', word)]:
            caught = self.refused(name, INNOCENT_CLIENT, 'S_OPERATION',
                                  'view and duty declarations must be private',
                                  directory=self.variant(name, text))
            self.assertEqual(caught.token.source, 'std/deque.vive')
        # Gate 11: the acquisition origin does not relax the parent gate; a
        # range-acquired resident still refuses a foreign parent instance.
        self.refused('range-acquired-foreign-parent',
                     TWO_DEQUES.replace('{acquire}', WRONG_INSTANCE_ARM.replace(
                         'match d.iter(a)', 'match d.range(a,0,2)')),
                     'S_RESOURCE',
                     "iterator argument belongs to a different parent")

    def test_missing_finalizer_points_to_imported_target(self):
        text = FACADE.read_text().replace('deque_drop[word]', 'missing_drop[word]')
        caught = self.refused('missing-finalizer', INNOCENT_CLIENT, 'S_LIBRARY',
                              'missing_drop', directory=self.variant('missing', text))
        token = caught.token
        self.assertEqual(token.source, 'std/deque.vive')
        self.assertTrue(text.splitlines()[token.line - 1][token.column - 1:].startswith('missing_drop'))

    def test_admission_controls(self):
        # Gate 12: the whole composition — acquisition, iter_len, two steps,
        # lexical close, then a parent edit after the close.
        with self.subTest(gate='valid-iteration-composition'):
            program = self.checked(CLIENT.format(
                arm=ARM, pre='',
                after='      match d.push_back(deq,9) { Err(_) => { closed:=d.release(deq); return 0; } Ok(_) => {} }\n',
                helper=''))
            self.assertIn('run', program.api()['functions'])
        # Gate 13: a partial window through range() iterates in window order.
        with self.subTest(gate='range-window'):
            program = self.checked(CLIENT.format(
                arm=RANGE_ARM,
                pre='      match d.push_back(deq,9) { Err(_) => { closed:=d.release(deq); return 0; } Ok(_) => {} }\n',
                after='', helper=''))
            self.assertIn('run', program.api()['functions'])
        # Gate 15: two residents from one parent iterate in nested arms.
        with self.subTest(gate='nested-iterators'):
            program = self.checked(CLIENT.format(arm=NESTED_ARM, pre='', after='', helper=''))
            self.assertIn('run', program.api()['functions'])

    def test_helpers_keep_the_exact_parent_and_cursor_positions(self):
        source = (ROOT/'surface/tests/modules/composition/deque_helpers.vive').read_text()
        for old, new, message in [
            ('read(q,other,outer,inner)', 'read(other,q,outer,inner)', 'different parent'),
            ('step(b,q)', 'step(b,other)', 'different parent'),
            ('b:d.Iter@q', 'b:d.Iter', '@parent'),
            ('edit b:d.Iter', 'view b:d.Iter', 'cannot be passed for edit'),
            ('other,outer,inner)', 'other,outer,outer)', 'must be distinct'),
        ]:
            self.refused(new, source.replace(old, new), 'S_RESOURCE', message)
        program = self.checked(source)
        self.assertEqual(program.api('read')['functions']['read']['origins'], {'a':'q', 'b':'q'})

        # Two independent cursors on one view see [7, 8] and [8].
        # The second step on the short range contributes 100 for exhaustion.
        cases = [(1, 124), (5, 0), (2**64 - 1, None)]
        for x, expected in cases:
            observed = request('run', **program.fields, entry='run', inputs=encode([x]))['observation']
            self.assertEqual(observed, {'status':'trap'} if expected is None else {'status':'ok','value':expected})
        for mode in ('inline', 'shared'):
            unit, lib = self.root/f'{mode}.vive', self.root/f'{mode}.so'
            unit.write_text(export(program, 'run', calls=mode)[0])
            code = subprocess.check_output([TOOLS/'nativeC', 'export', unit, 'surface_export', 'vive_run'])
            subprocess.run(['clang', '-x', 'c', '-O2', '-shared', '-fPIC', '-I', ROOT/'core/runtime',
                            '-o', lib, '-'], input=code, check=True)
            run = ct.CDLL(str(lib)).vive_run
            run.argtypes = [ct.c_uint64, ct.POINTER(ct.c_uint64)]
            run.restype = ct.c_bool
            for x, expected in cases:
                out = ct.c_uint64(77)
                self.assertEqual((run(x, ct.byref(out)), out.value),
                                 (False, 77) if expected is None else (True, expected))

    def test_core_export_drop_control(self):
        # Gate 14: the Source gates project onto a real Core custody check.
        # Dropping the iterator between the acquisition and iter_next must be
        # refused by Core itself, on the emitted export.
        program = self.checked(CLIENT.format(arm=ARM, pre='', after='', helper=''))
        core, mapping = export(program, 'run')
        self.assertTrue(mapping)
        emitted = self.root/'export-inline.vive'
        emitted.write_text(core)
        admitted = subprocess.run([TOOLS/'vive', 'check', emitted],
                                  capture_output=True, text=True, timeout=120)
        self.assertEqual(admitted.returncode, 0, admitted.stdout + admitted.stderr)
        target = next(line for line in core.splitlines() if 'call deque_iter_next<word> ' in line)
        cursor = target.split()[3]
        dropped = self.root/'export-dropped.vive'
        dropped.write_text(core.replace(target, f'  drop {cursor}\n' + target, 1))
        refused = subprocess.run([TOOLS/'vive', 'check', dropped],
                                 capture_output=True, text=True, timeout=120)
        self.assertNotEqual(refused.returncode, 0, refused.stdout + refused.stderr)
        self.assertIn('not definitely live', refused.stderr)


if __name__ == '__main__':
    unittest.main()
