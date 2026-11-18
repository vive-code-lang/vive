"""Known-context tagged joins preserve complete words and existing boundaries."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component import test_unchanged_scalar_match as previous

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/outcome-match-value'
CASES = json.loads((PACKET / 'CASES.json').read_text())
APIS = json.loads((PACKET / 'API-SELECTION.json').read_text())['entries']
FENCES = json.loads((PACKET / 'FENCES.json').read_text())


def materialize(spec):
    if 'source' in spec:
        return spec['source']
    source = (PACKET / spec['base']).read_text()
    for edit in spec['edits']:
        if source.count(edit['old']) != edit['count']:
            raise AssertionError('frozen edit count differs')
        source = source.replace(edit['old'], edit['new'])
    return source


class OutcomeMatchValue(unittest.TestCase):
    core_admits = previous.UnchangedScalarMatch.core_admits
    provider = previous.UnchangedScalarMatch.provider

    def test_statement_and_expression_forms_preserve_selected_APIs_and_Core(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            for actor, files in CASES['actors'].items():
                for treatment in ('control', 'candidate'):
                    checked = load(PACKET / files[treatment])
                    for entry, literal in APIS[actor].items():
                        with self.subTest(actor=actor, treatment=treatment, entry=entry):
                            fingerprint = hashlib.sha256(json.dumps(
                                literal, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                            self.assertEqual(checked.api(entry), dict(literal, fingerprint=fingerprint))
                            for mode in ('inline', 'shared'):
                                core, mapping = export(checked, entry, calls=mode)
                                self.assertTrue(mapping)
                                path = directory / f'{actor}-{treatment}-{entry}-{mode}.vive'
                                path.write_text(core)
                                self.core_admits(path)

    def test_valid_controls_precede_nominal_scope_static_and_resource_refusals(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            for row in FENCES['rows']:
                with self.subTest(case=row['id']):
                    library = self.provider(ROOT / row['provider'], directory) if row.get('provider') else None
                    path = directory / (row['id'] + '.vive')
                    load(path, library, source=materialize(row['control']))
                    if row['id'] == 'resource-graph-outcome-result':
                        # S027 adopts this exact historical keep actor.
                        checked = load(path, library, source=materialize(row['candidate']))
                        for mode in ('inline', 'shared'):
                            core, _ = export(checked, 'run', calls=mode)
                            emitted = directory / ('adopted-keep-outcome-' + mode + '.vive')
                            emitted.write_text(core)
                            self.core_admits(emitted)
                        continue
                    with self.assertRaises(Diagnostic) as caught:
                        load(path, library, source=materialize(row['candidate']))
                    self.assertEqual(caught.exception.code, row['expected_code'])
                    self.assertNotEqual(caught.exception.code, 'S_SYNTAX')

    def test_historical_adoptions_preserve_frozen_sources_and_exact_API(self):
        adoption = json.loads((PACKET / 'ADOPTION.json').read_text())
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            for item in adoption['rows']:
                original = ROOT / item['historical_fixture']
                self.assertEqual(hashlib.sha256(original.read_bytes()).hexdigest(), item['historical_sha256'])
                row = next(r for r in json.loads(original.read_text())['rows'] if r['id'] == item['id'])
                path = directory / (item['id'] + '.vive')
                explicit = load(path, source=row['control'])
                inferred = load(path, source=row['candidate'])
                self.assertEqual(explicit.api('run'), inferred.api('run'))
                for mode in ('inline', 'shared'):
                    core, _ = export(inferred, 'run', calls=mode)
                    emitted = directory / (item['id'] + '-' + mode + '.vive')
                    emitted.write_text(core)
                    self.core_admits(emitted)

    def test_one_word_nullary_result_and_nested_payload_refusal(self):
        source = '''module nullary_join;
        pub domain Gate=0..1; pub domain Out=0..99;
        domain Code=0..0; sum Choice { Empty }
        probe(gate:Gate)->Result[Code,Code] {
          if gate==0 { return Ok(0); } return Err(0);
        }
        pub run(gate:Gate)->Out {
          picked:Choice := match probe(gate) { Ok(_) => Empty(); Err(_) => Empty(); };
          match picked { Empty => { return 17; } }
        }
        '''
        control = 'module nested; domain N=2..9; domain Code=0..0; sum Box { Have(N) } pub run()->N { return 2; }'
        candidate = control.replace('Have(N)', 'Have(Result[N,Code])')
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            checked = load(directory / 'nullary.vive', source=source)
            for mode in ('inline', 'shared'):
                core, _ = export(checked, 'run', calls=mode)
                path = directory / (mode + '.vive')
                path.write_text(core)
                self.core_admits(path)
            load(directory / 'nested.vive', source=control)
            with self.assertRaises(Diagnostic) as caught:
                load(directory / 'nested.vive', source=candidate)
            self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')


if __name__ == '__main__':
    unittest.main()
