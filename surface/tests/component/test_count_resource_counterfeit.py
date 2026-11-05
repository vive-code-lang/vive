"""Harness-only checks; no primary receipt or language target is fabricated."""
from copy import deepcopy
from importlib import import_module
import subprocess
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

ROOT = Path(__file__).resolve().parents[3]
draft = import_module('surface.tests.resources.count-iteration.counterfeit_runtime')
HERE = ROOT / draft.REL / 'counterfeits'
PRODUCER = Path(draft.__file__).resolve()
intake = draft.load_intake()
rt = intake.rt
source = rt.decode((HERE / 'source-break/control.json').read_text())
latch = rt.decode((HERE / 'core-latch/control.json').read_text())



def items():
    result = []
    for name, control, answer, fresh_source, fresh_c, style in (
        ('Source-break-inline', source, 'counterfeit', True, True, 'inline'),
        ('Source-break-shared', source, 'counterfeit', True, True, 'shared'),
        ('latch-baseline', latch, 'baseline', False, False, 'shared'),
        ('latch-mutant', latch, 'counterfeit', False, True, 'shared')):
        root = '$RUN_ROOT/native/' + name
        result.append(dict(id=name, control=control, answer=answer, fresh_Source=fresh_source,
            fresh_C=fresh_c, style=style, core=root + '/generated.vive', map=root + '/source-map.json',
            c=root + '/generated.c', macro='VIVE_OBSERVER_REPORT', rows=[dict(inputs=control['inputs'])], outputs=3))
    return result


def command(spec, stdout):
    result = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
    result.update(outcome='completed', returncode=0, stdout=stdout, stderr='',
        launcher_argv=['/synthetic/python', str(PRODUCER), '--_exec', *spec['argv']])
    return result


class CounterfeitHarnessTests(unittest.TestCase):
    def test_six_inputs_equal_their_preexecution_freeze(self):
        self.assertEqual(len(draft.PACKET_FILES), 6)
        self.assertTrue(all(name.endswith(('.vive', '.json')) for name in draft.PACKET_FILES))
        for path in ('source-break/candidate.vive', 'source-break/control.json', 'source-break/frozen-row.json',
                     'core-latch/anchors.json', 'core-latch/control.json', 'core-latch/seed-row.json'):
            frozen = subprocess.run(['git', 'show', 'e8fef1f15268d77b23c2fdbe499f65582179b76a:' + draft.REL + 'counterfeits/' + path], cwd=ROOT, capture_output=True, check=True).stdout
            self.assertEqual((HERE / path).read_bytes(), frozen)

    def test_synthetic_latch_shape_private_prefix_and_exact_mutation(self):
        # Shape-only document: never offered as admitted or executed Core.
        anchors = rt.decode((HERE / 'core-latch/anchors.json').read_text())
        text = ('private ' + anchors['exact_procedure_header'] + '\n' +
                ''.join(anchors['required_same_procedure_fragments']) +
                anchors['expected_complete_before_block'] + 'end\n')
        add_line = next(i for i, line in enumerate(text.splitlines(), 1) if line == '  add v10 v10 1')
        mapping = dict(source='source.vive', mappings=[dict(core_line=i, line=22, column=3)
                                                     for i in (add_line, add_line+1)])
        changed = draft.strict_latch(text, mapping, anchors)
        self.assertEqual(changed, text.replace(anchors['expected_complete_before_block'], anchors['expected_complete_after_block'], 1))
        for bad in (text.replace('private ' + anchors['exact_procedure_header'], 'unreviewed ' + anchors['exact_procedure_header']),
                    text + anchors['expected_complete_before_block']):
            with self.assertRaises(ValueError):
                draft.strict_latch(bad, mapping, anchors)
        mapping['mappings'][0]['line'] = 23
        with self.assertRaises(ValueError):
            draft.strict_latch(text, mapping, anchors)

    def test_exact_64_actor_program_and_fresh_reuse_counts(self):
        f = dict(providers=dict(reader=dict(entry=draft.REL + 'preserved/provider.vive')))
        plan = draft.plan(items(), f, dict(python='/python', cc='/cc', lake='/lake'),
            SimpleNamespace(MODES=dict(O0=['-O0'], O2=['-O2'], sanitized=['-O1', '-fsanitize=address,undefined'])), rt)
        self.assertEqual(len(plan), 64)
        for kind, count in [('emit', 2), ('export', 3), ('reference', 4), ('native', 12), ('build', 12), ('grant-denial', 6)]:
            self.assertEqual(sum(spec['kind'] == kind for spec in plan), count)
        self.assertEqual(len({spec['label'] for spec in plan}), 64)

    def test_wrong_answer_required_not_arbitrary_difference(self):
        spec = dict(label='synthetic-Reference', argv=['/synthetic/Reference'], cwd='$VIVE_ROOT/core',
            timeout=300, kind='reference', unit='Source-break-inline')
        row = command(spec, json.dumps(source['counterfeit']['Reference']))
        draft.score(spec, row, {}, items(), {}, {}, {}, rt)
        for answer in (source['baseline']['Reference'], dict(inputs=source['inputs'], ok=False, words=[], fault=None),
                       dict(inputs=source['inputs'], ok=False, words=[], fault='unexpected Fault')):
            bad = dict(row, stdout=json.dumps(answer))
            with self.assertRaises(ValueError):
                draft.score(spec, bad, {}, items(), {}, {}, {}, rt)

    def test_counterfeit_failure_label_and_first_failure(self):
        cls = draft.receiver_class(intake)
        obj = object.__new__(cls)
        obj.data = dict(failures=[], first_failure=None)
        obj.norm = str; obj.save = lambda: None
        obj.fail(ValueError('first'), 'intake')
        obj.fail(ValueError('second'), 'seal')
        self.assertEqual(obj.data['status'], 'failed-counterfeit-controls')
        self.assertEqual(obj.data['first_failure']['message'], 'first')

    def test_synthetic_seal_metadata_stage_and_cleanup_corruptions(self):
        """Synthetic inventory only, with no primary status or client authority."""
        primary = dict(files=[dict(path="synthetic-inventory-only")])
        selected = [dict(items()[0], fresh_Source=False, fresh_C=False)]
        specs = [dict(label='synthetic-native-' + name, argv=['/synthetic/native-' + name], cwd='$VIVE_ROOT/core',
            timeout=300, kind='native', unit=selected[0]['id'], binary='/synthetic-' + name + '.bin', retire=True)
            for name in ('A', 'B')]
        argv = [['git', 'rev-parse', 'HEAD'], ['git', 'status', '--porcelain', '--', *rt.DEPENDENCIES]]
        guard_git = [dict(argv=a, cwd='$VIVE_ROOT', timeout=30, outcome='completed', returncode=0,
                         stdout='fixture-source\n' if i == 0 else '', stderr='') for i, a in enumerate(argv)]
        data = dict(status='awaiting-counterfeit-seal', source_revision='fixture-source', source_objects={'core': 'fixture-core'},
            failures=[], first_failure=None, cleanup_errors=[], remaining_outputs=[], files=[], projections=[],
            commands=[command(spec, json.dumps(source['counterfeit']['native_observer'])) for spec in specs],
            comparisons=[dict(label=spec['label'], unit=spec['unit'], exact_literal_match=True,
                original_oracle_rejected=True, baseline_answer_preserved=False) for spec in specs],
            git_commands=[deepcopy(row) for _ in range(6) for row in guard_git],
            guards=[dict(phase=phase, first=i*2, last=i*2+2, protected=0) for i, phase in enumerate([
                'initial', *(p + ':' + s['label'] for s in specs for p in ('before', 'after')), 'final'])],
            cleanup=[dict(path=spec['binary'], after=spec['label'], consumers=[], removed=True, absent=True,
                bytes=1, allocated_bytes=512) for spec in specs], recovered_bytes=2, recovered_allocated_bytes=1024,
            primary_physical_checks=[dict(phase=p, files=len(primary['files'])) for p in ('before', 'after')])
        expected = dict(end=2, keys=sorted(data), protected_after_setup=0, git=deepcopy(guard_git),
            bindings={key: deepcopy(data[key]) for key in ('source_revision', 'source_objects')})
        with TemporaryDirectory(prefix='vive-synthetic-seal-') as directory:
            out = Path(directory)
            receiver = SimpleNamespace(h_runtime=rt, out=out, norm=str, physical=lambda p: Path(p),
                tools=dict(python='/synthetic/python'), h={}, primary=primary, items=selected,
                trusted_files=[], trusted_projections=[], args=SimpleNamespace(source_revision='fixture-source'))
            def check(value):
                (out / 'report.json').write_text(json.dumps(value))
                return draft.validate_seal(receiver, specs, expected)
            self.assertTrue(check(data))
            cases = []
            bad = deepcopy(data); bad['source_revision'] = 'stale'; cases.append(bad)
            bad = deepcopy(data); bad['source_objects']['core'] = 'stale'; cases.append(bad)
            bad = deepcopy(data); bad['commands'] = []; cases.append(bad)
            bad = deepcopy(data); bad['commands'].reverse(); cases.append(bad)
            bad = deepcopy(data); bad['guards'][1], bad['guards'][2] = bad['guards'][2], bad['guards'][1]; cases.append(bad)
            bad = deepcopy(data); bad['cleanup'] = []; cases.append(bad)
            bad = deepcopy(data); bad['cleanup'].reverse(); cases.append(bad)
            bad = deepcopy(data); bad['cleanup'][0]['after'] = 'early'; cases.append(bad)
            bad = deepcopy(data); bad['extra_claim'] = True; cases.append(bad)
            bad = deepcopy(data); bad['guards'][1]['protected'] = 1; cases.append(bad)
            bad = deepcopy(data); bad['git_commands'][2]['timeout'] = 31; cases.append(bad)
            for bad in cases:
                with self.assertRaises((ValueError, KeyError, IndexError)):
                    check(bad)


if __name__ == '__main__':
    unittest.main()
