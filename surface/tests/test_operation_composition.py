"""A released buffer does not discharge the separate late acknowledgement duty."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.composition.evidence import validate_source, validate_words
from surface.tests.operations.split.evidence import validate

RESULTS = Path(__file__).resolve().parents[2]/'docs/spec/results'


class OperationComposition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = json.loads((RESULTS/'surface-operation-composition-source.json').read_text())
        cls.runtime = json.loads((RESULTS/'surface-operation-composition-runtime.json').read_text())

    def test_source_custody_and_locations(self):
        validate_source(self.source)
        for mutation in ('missing-positive', 'wrong-location', 'wrong-reason', 'overwritten-input'):
            changed = deepcopy(self.source)
            row = changed['checks'][0]
            if mutation == 'missing-positive': del row['positive']
            elif mutation == 'wrong-location':
                row['negative']['stderr'] = row['negative']['stderr'].replace(':10:', ':11:')
            elif mutation == 'wrong-reason': row['negative']['stderr'] = 'parse error'
            else: row['negative']['argv'] = row['positive']['argv']
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate_source(changed)

    def test_runtime_keeps_the_independent_oracle_and_remains_core_only(self):
        validate(self.runtime, composition=True)
        for profile in ({}, {'surface': True}, {'planned': True}, {'literal': True}):
            with self.subTest(profile=profile), self.assertRaises(AssertionError):
                validate(self.runtime, **profile)

    def test_missing_release_or_wrong_buffer_content_cannot_qualify(self):
        for field in ('releases', 'final_word'):
            changed = deepcopy(self.runtime)
            row = changed['observations']['baseline-clang_O0'][0]
            row['observed'][field] = 0
            label = 'baseline-clang_O0-'+row['case']+'-'+str(row['denied'])
            receipt = next(c for c in changed['commands'] if c['label'] == label)
            receipt['stdout'] = json.dumps(row['observed'])+'\n'
            with self.subTest(field=field), self.assertRaises(AssertionError):
                validate(changed, composition=True)

    def test_generated_plan_uses_public_metadata_without_claiming_source_admission(self):
        record = json.loads((RESULTS/'surface-operation-branch-plan.json').read_text())
        validate(record, composition_plan=True)
        with self.assertRaises(AssertionError): validate(record, surface=True)
        for mutation in ('missing-query', 'private-query', 'lost-refusal-role'):
            changed = deepcopy(record)
            query = next(c for c in changed['commands'] if c['label'] == 'provider-query')
            if mutation == 'missing-query': changed['commands'].remove(query)
            elif mutation == 'private-query': query['argv'].append('--within')
            else:
                interface = json.loads(query['stdout'])
                operation = next(p for p in interface['procedures'] if p['name'] == 'target_first')
                next(f for f in operation['formals'] if f['name'] == 'both')['err'] = False
                query['stdout'] = json.dumps(interface)
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(changed, composition_plan=True)

    def test_full_width_words_do_not_hide_truncation_or_cleanup_changes(self):
        record = json.loads((RESULTS/'surface-operation-branch-words.json').read_text())
        validate_words(record)
        for mutation in ('truncated', 'signed', 'wrong-release', 'missing-denial', 'nonfatal-sanitizer', 'dirty-source'):
            changed = deepcopy(record)
            key = 'word-last-O2-0'
            observed = changed['observations'][key]
            if mutation == 'truncated': observed['words'][1] = 2**32-1
            elif mutation == 'signed': observed['words'][1] = -1
            elif mutation == 'wrong-release': observed['final_word'] = 0
            elif mutation == 'missing-denial': del changed['observations']['word-last-O2-1']
            elif mutation == 'nonfatal-sanitizer':
                next(c for c in changed['commands'] if c['label'] == 'word-last-sanitized-cc')['argv'].remove('-fno-sanitize-recover=all')
            else: changed['source_after']['changes'].append(' M surface/compiler/operation_branches.py')
            next(c for c in changed['commands'] if c['label'] == key)['stdout'] = json.dumps(observed)+'\n'
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                validate_words(changed)

    def test_return_order_regression_keeps_both_failed_and_repaired_behavior(self):
        record = json.loads((RESULTS/'surface-operation-branch-ordering.json').read_text())
        validate_words(record, ordering=True)
        changed = deepcopy(record)
        key = 'reversed-words-O2-0'
        changed['observations'][key]['words'][1] = 2010
        next(c for c in changed['commands'] if c['label'] == key)['stdout'] = json.dumps(changed['observations'][key])+'\n'
        with self.assertRaises(AssertionError): validate_words(changed, ordering=True)

    def test_compact_core_control_requires_explicit_ordinary_cleanup(self):
        source = json.loads((RESULTS/'surface-operation-composition-cleanup.json').read_text())
        runtime = json.loads((RESULTS/'surface-operation-composition-compact.json').read_text())
        validate_source(source, compact=True)
        validate(runtime, composition_compact=True)
        changed = deepcopy(source)
        changed['checks'][0]['negative']['stderr'] = 'unrelated parse error'
        with self.assertRaises(AssertionError): validate_source(changed, compact=True)


if __name__ == '__main__':
    unittest.main()
