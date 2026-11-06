"""Pure receiver controls. No Source/Core/native process or execution evidence."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'surface/vive').is_file())
PACKET = ROOT / 'surface/tests/resources/count-iteration/scopes'


def load(private, public, name):
    path = Path(__file__).with_name(private)
    if not path.is_file(): path = PACKET / public
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); sys.modules[name] = module; spec.loader.exec_module(module)
    return module


c = load('codecs.py', 'runtime_codecs.py', '_r2_pure_codecs')
p = load('plan.py', 'runtime_plan.py', '_r2_pure_plan')
pr = load('prerequisites.py', 'runtime_prerequisites.py', '_r2_pure_prerequisites')
ad = load('no_private_admission_sibling.py', 'admission.py', '_r2_pure_admission')


def rows():
    return c.rows(json.loads((PACKET / 'matrix.json').read_text()),
                  json.loads((PACKET / 'additions/matrix.json').read_text()))


def offered_plan():
    out = ROOT / '.local/never-created-r2-pure-plan'; scripts = {}; sources = []; units = []; literals = rows()
    for row in literals:
        key = row['provider_kind'] + ':' + c.canonical(row['provider'])
        if key not in scripts:
            ident = 'script-' + str(len(scripts)).zfill(2)
            scripts[key] = dict(id=ident, kind=row['provider_kind'], path=out / 'scripted' / ident / 'provider.vive')
    for policy in ('keep', 'replace'):
        for template, entries in ad.MODULES.items():
            api = ad.public_api(ad.expand((PACKET / template).read_text(), policy), entries)
            ident = template.removesuffix('.vive.in').replace('/', '-') + '-' + policy
            source = dict(id=ident, path=out / (ident + '.vive'), provider='lease' if template == 'lease.vive.in' else 'reader')
            sources.append(source)
            for entry in entries:
                selected = [r for r in literals if r['template'] == template and r['entry'] == entry]
                for style in ('inline', 'shared'):
                    name = ident + '-' + entry + '-' + style; directory = out / name; groups = []
                    for key, script in scripts.items():
                        part = [r for r in selected if r['provider_kind'] + ':' + c.canonical(r['provider']) == key]
                        if part: groups.append(dict(script=script, rows=part, path=out / 'reference' / name / script['id'] / 'client.vive'))
                    units.append(dict(id=name, directory=directory, core=directory / 'generated.vive', source=source,
                        entry=entry, style=style, arity=len(api['functions'][entry]['parameters']), rows=selected, groups=groups))
    r = SimpleNamespace(root=ROOT, out=out, codec=c, sources=sources, scripts=scripts, units=units,
        providers={k: out / 'providers' / (k + '.vive') for k in ('reader', 'lease')},
        tools=dict(python='/never/python', lake='/never/lake', cc='/never/cc'), transport=out / 'result.c', observer=out / 'observer.c')
    profiles = SimpleNamespace(REFERENCE='surface/tests/results/Reference.lean', MODES=dict(
        O0=['-O0'], O2=['-O2'], sanitized=['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']))
    return r, profiles


class RuntimePreflight(unittest.TestCase):
    def setUp(self):
        guard = patch('subprocess.Popen', side_effect=AssertionError('pure check launched a process'))
        guard.start(); self.addCleanup(guard.stop); self.rows = rows()

    def test_39_literal_inventory_and_existing_worker_reuse(self):
        self.assertEqual(len(self.rows), 39)
        self.assertEqual(sum(r['provider_kind'] == 'lease' for r in self.rows), 3)
        self.assertEqual(sum(r['cohort'] == 'additive5' for r in self.rows), 5)
        self.assertEqual(next(r for r in self.rows if r['id'].startswith('A02'))['template'], 'worker.vive.in')
        original = json.loads((PACKET / 'matrix.json').read_text()); original['cases'].pop()
        with self.assertRaises(ValueError): c.rows(original, json.loads((PACKET / 'additions/matrix.json').read_text()))

    def test_policy_error_zero_and_trap_are_distinct(self):
        row = next(r for r in self.rows if r['id'].startswith('R06'))
        self.assertEqual(c.result_literal(row['keep']), dict(ok=True, words=[1, 0], fault=None))
        self.assertEqual(c.result_literal(row['replace']), dict(ok=True, words=[1, 9], fault=None))
        with self.assertRaises(ValueError): c.check_native(c.native_literal(row, 'replace'), row, 'keep')
        self.assertEqual(c.result_literal(['Trap']), dict(ok=False, words=[], fault=None))

    def test_false_writes_padding_identity_and_events_cannot_be_filled(self):
        row = next(r for r in self.rows if r['id'].startswith('R27')); raw = c.native_literal(row, 'keep')
        for mutate in (lambda x: x['outputs_after'].__setitem__(0, 77),
                       lambda x: x['physical'].update(logical_native_token=0), lambda x: x['events'].reverse()):
            bad = deepcopy(raw); mutate(bad)
            with self.assertRaises(ValueError): c.check_native(bad, row, 'keep')
        row = self.rows[0]; raw = c.native_literal(row, 'keep'); raw['outputs_after'][2] = 93
        with self.assertRaises(ValueError): c.check_native(raw, row, 'keep')
        raw = c.native_literal(row, 'keep'); raw['acquisitions'] = True
        with self.assertRaises(ValueError): c.check_native(raw, row, 'keep')

    def test_Lease_prefix_only_projection_and_unknown_event(self):
        row = next(r for r in self.rows if r['id'].startswith('L02')); raw = c.native_literal(row, 'keep')
        view = c.check_native(raw, row, 'keep')
        self.assertEqual(raw['events'], ['open:ok', 'read:err:0', 'close:err:9'])
        self.assertEqual(view['events'], row['events']); self.assertEqual(view['physical'], raw['physical'])
        with self.assertRaises(ValueError): c.lease_events(['unexpected:ok'])

    def test_exact_two_word_Core_and_C_ABI(self):
        fields = [dict(ty={'kind': 'word'}, entry=True, ok=True, err=True)] + [
            dict(ty={'kind': 'word'}, entry=False, ok=True, err=False) for _ in range(2)]
        interface = dict(procedures=[dict(name='surface_export', params=[], keyParams=[], orderParams=[], formals=fields)])
        c.check_core_abi(interface, 1)
        bad = deepcopy(interface); bad['procedures'][0]['formals'].append(fields[-1])
        with self.assertRaises(ValueError): c.check_core_abi(bad, 1)
        text = 'bool vive_r2_entry(uint64_t a, uint64_t *r0, uint64_t *r1) { return true; }'
        c.check_c_abi(text, 1)
        with self.assertRaises(ValueError): c.check_c_abi(text.replace('*r1)', '*r1, uint64_t *padding)'), 1)
        with self.assertRaises(ValueError): c.check_c_abi(text.replace('uint64_t a', 'bool a'), 1)

    def test_actual_input_order_and_only_zero_padding(self):
        for row in self.rows:
            argv = c.native_arguments(row)
            self.assertEqual(len(argv), 13); self.assertEqual(argv[:len(row['inputs'])], row['inputs'])
            self.assertEqual(argv[len(row['inputs']):3], [0] * (3 - len(row['inputs'])))

    def test_exact_primary_plan_and_last_consumers(self):
        offered, profiles = offered_plan(); plan, counts = p.build(offered, profiles)
        self.assertEqual(len(plan), 1358)
        self.assertEqual((counts['Reference'], counts['native'], counts['build'], counts['grant-denial']), (112, 468, 144, 144))
        self.assertEqual(sum(len(u['rows']) for u in offered.units), 156)
        self.assertEqual(sum(s.get('retire', False) for s in plan), 144); self.assertFalse(offered.out.exists())
        offered.units.pop()
        with self.assertRaises(ValueError): p.build(offered, profiles)

    def test_missing_prerequisites_fail_before_recount(self):
        with self.assertRaises(ValueError): pr.reader({}, None, None, ROOT)
        with self.assertRaises(ValueError): pr.transport({}, None, ROOT)
        with self.assertRaises(ValueError): pr.lease({}, SimpleNamespace(PASSED='EXPECTED', CORE='CORE'),
            None, None, SimpleNamespace(rt=None), [], {}, '', '', ROOT)

    def test_payload_bounds_and_SourceMap_cleanup_route(self):
        lines = ['proc synthetic', 'call open_reader h v -> opened open_bad', 'opened:',
            'call read_reader h v -> read_good read_bad', 'read_good:', 'le v 63 else cleanup', 'jump ordinary',
            'read_bad:', 'le v 63 else cleanup', 'jump ordinary', 'open_bad:', 'le v 63 else done', 'jump done',
            'ordinary:', 'call close_reader h v -> close_good close_bad', 'close_good:', 'le v 0 else done', 'jump done',
            'close_bad:', 'le v 63 else done', 'jump done', 'cleanup:', 'call close_reader h v -> trap_good trap_bad',
            'trap_good:', 'jump done', 'trap_bad:', 'jump done', 'done:', 'return ok', 'end']
        source = 'using keep h := open_reader();\nv := read_reader(h)?;\ndone := close_reader(h)?;\n'
        mapping = []; origin = 1
        for number, line in enumerate(lines, 1):
            if line == 'opened:': origin = 2
            if line == 'open_bad:': origin = 1
            if line == 'ordinary:': origin = 3
            if line == 'cleanup:': origin = 1
            mapping.append(dict(core_line=number, line=origin, column=1))
        text = '\n'.join(lines) + '\n'
        facts = c.payload_guards(text, {'mappings': mapping}, True, source)
        self.assertEqual(sum(f['mode'] == 'trap-cleanup' for f in facts), 1)
        with self.assertRaises(ValueError): c.payload_guards(text.replace('le v 63', 'le v 64', 1), {'mappings': mapping}, True, source)
        bad = deepcopy(mapping); bad[5]['line'] = 3
        with self.assertRaises(ValueError): c.payload_guards(text, {'mappings': bad}, True, source)
        bad = deepcopy(mapping); bad[22]['line'] = 3
        with self.assertRaises(ValueError): c.payload_guards(text, {'mappings': bad}, True, source)


if __name__ == '__main__':
    unittest.main()
