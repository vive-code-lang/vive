"""Informed alias inputs and exact stage program; no primary or target run."""
from copy import deepcopy
from importlib import import_module
from pathlib import Path
import unittest


alias = import_module('surface.tests.resources.count-iteration.alias_runtime')
rt = alias.rt
ROOT = Path(__file__).resolve().parents[3]
helpers = rt.helpers()


def git(*args):
    result = helpers['processes'].run_process(['git', *args], cwd=ROOT, timeout=30)
    if result.returncode or result.stderr:
        raise ValueError('immutable input read failed')
    return result.stdout


class CountResourceAliasPlan(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.f = rt.read_contracts(git, helpers['contract'])
        cls.f['providers'] = rt.provider_inventory(cls.f, git)
        cls.packet = rt.decode((ROOT / alias.REL / 'supplement/aliases.json').read_text())
        cls.items = []
        for provider, context, arity in (('M1', 'M1-candidate', 1), ('reader', 'legacy-candidate', 3)):
            for style in helpers['contract'].STYLES:
                item = deepcopy(next(i for i in cls.f['units'] if i['id'] == context + '-run-' + style))
                item['rows'] = [r for r in cls.packet['cases'] if len(r['inputs']) == arity]
                item['provider_id'] = provider
                cls.items.append(item)
        cls.plan = alias.plan(cls.items, cls.f, dict(lake='/lake', cc='/cc', python='/python'), helpers['contract'])

    def test_exact_70_actor_program_has_no_new_source_or_nativeC_translation(self):
        self.assertEqual(len(self.plan), 70)
        self.assertEqual(len({s['label'] for s in self.plan}), 70)
        for kind, count in (('reference', 8), ('native', 24), ('build', 12)):
            self.assertEqual(sum(s['kind'] == kind for s in self.plan), count)
        self.assertFalse(any('emit-core-export' in s['argv'] or 'export' in s['argv'] for s in self.plan))
        self.assertEqual(len(self.items), 4)

    def test_informed_sources_and_full_width_arguments_match_literal_freeze(self):
        rows = self.packet['cases']
        self.assertEqual([r['inputs'] for r in rows], [[2**32], [2**32+1], [2**32, 0, 0], [2**32+1, 0, 0]])
        for row in rows:
            with self.subTest(row=row['id']):
                source = ROOT / alias.REL / 'supplement' / row['source']['source_copy']
                self.assertEqual(source.read_text(), git('show', row['source']['revision'] + ':' + row['source']['path']))
                self.assertEqual(helpers['contract'].native_arguments(row), row['native_argv'])
                self.assertEqual(row['provider']['bytes'], [2, 3, 5])
        for spec in self.plan:
            if spec['kind'] == 'native':
                row = next(r for r in rows if r['id'] == spec['row'])
                self.assertEqual(spec['argv'][1:], list(map(str, row['native_argv'])))

    def record(self, spec, payload):
        row = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
        row.update(outcome='completed', returncode=0, stderr='', stdout=rt.json.dumps(payload))
        return row

    def test_reference_must_echo_high_bits_and_distinguish_fault(self):
        spec = next(s for s in self.plan if s['kind'] == 'reference')
        literal = next(r for r in self.packet['cases'] if r['id'] == spec['row'])
        row = self.record(spec, literal['expected_Reference'])
        alias.validate_actor(spec, row, {}, self.items, self.packet['cases'], helpers, {})
        for field, value in (('inputs', [0]), ('fault', 'unexpected Core Fault'), ('ok', True)):
            bad = deepcopy(literal['expected_Reference']); bad[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                alias.validate_actor(spec, self.record(spec, bad), {}, self.items, self.packet['cases'], helpers, {})

    def test_native_requires_no_callbacks_and_untouched_output_places(self):
        spec = next(s for s in self.plan if s['kind'] == 'native')
        literal = next(r for r in self.packet['cases'] if r['id'] == spec['row'])
        alias.validate_actor(spec, self.record(spec, literal['expected_native']), {}, self.items, self.packet['cases'], helpers, {})
        for field, value in (('outputs_after', [0]), ('events', ['open:ok']), ('acquisitions', 1)):
            bad = deepcopy(literal['expected_native']); bad[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                alias.validate_actor(spec, self.record(spec, bad), {}, self.items, self.packet['cases'], helpers, {})

    def test_process_failure_is_not_an_entry_rejection(self):
        spec = next(s for s in self.plan if s['kind'] == 'native')
        literal = next(r for r in self.packet['cases'] if r['id'] == spec['row'])
        row = self.record(spec, literal['expected_native']); row['returncode'] = -6
        with self.assertRaises(ValueError):
            alias.validate_actor(spec, row, {}, self.items, self.packet['cases'], helpers, {})


if __name__ == '__main__':
    unittest.main()
