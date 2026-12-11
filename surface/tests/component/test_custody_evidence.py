# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent owned-evidence controls; actual host checking, simulated external work."""
from contextlib import ExitStack
from copy import deepcopy
from dataclasses import FrozenInstanceError, fields
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parents[2]
NAMES = tuple('test_F%02d'%n for n in range(1, 9))


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode()


def object_id(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def cases(base, candidate):
    # Reuse setup/independent manual equations; never edit/infer new expected
    # facts from the candidate. Discovery selects the eight evidence methods.
    class EvidenceCases(base.PrivateJoinCases):
        def setUp(self):
            binding = patch.object(base, 'join', candidate)
            binding.start(); self.addCleanup(binding.stop)
            super().setUp()
            from surface.tools import authored_source
            frontend = patch.object(authored_source, 'request', wraps=authored_source.request)
            self.frontend = frontend.start(); self.addCleanup(frontend.stop)

        def assert_only_source_context_requested(self):
            self.assertEqual([call.args[0] for call in self.frontend.call_args_list],
                             ['authoring-graph', 'authoring-context'])

        def body_offsets(self):
            start = self.text.index('{', self.text.index('worker('))
            end = self.text.index('\n}', start)+2
            return [start, end]

        def expected_objects(self):
            return dict(source=tuple((logical, actual, raw, object_id(raw))
                                     for logical, actual, raw in self.source_rows),
                provider=tuple((name, text.encode(), object_id(text.encode()))
                               for name, text in self.provider_rows),
                interface=(canonical(self.interface), object_id(canonical(self.interface))))

        def expected_observation(self, legacyreply):
            # legacyreply is compared as the complete old-field observation;
            # it is not used as an oracle for semantic Source/fact expectations.
            return dict(legacyreply=deepcopy(legacyreply), request=self.expected_request(),
                expected_header=deepcopy(self.header), producer=deepcopy(self.producer),
                function=dict(file='lease_prefix.vive', ordinal=3, name_span=[11,1,11,7], name='worker'),
                body_offsets=self.body_offsets(), offset_units='unicode-codepoints',
                source_profile='readonly-bytes', checked_source_profile='control')

        def test_F01(self):
            answer = self.inspect(); evidence = answer.evidence
            self.assertEqual([f.name for f in fields(evidence)], ['objects','observation_json','worker_stdout'])
            self.assertEqual(type(evidence.observation_json), bytes)
            self.assertEqual(evidence.observation_json, canonical(self.expected_observation(answer.legacyreply)))
            self.assertEqual(evidence.observation, self.expected_observation(answer.legacyreply))
            expected = self.expected_objects()
            for name in ('source','provider','interface'):
                self.assertEqual(getattr(evidence.objects, name), expected[name])
            manual_result = dict(status='collected-internal-captured-bridge', facts=deepcopy(self.facts),
                dependencies=self.expected_dependencies(), query_admission='checked-provider-observations',
                core_admission='not-run', public_basis=False)
            self.assertEqual(evidence.worker_stdout, canonical({**deepcopy(self.header),'result':manual_result})+b'\n')
            self.assertEqual(answer.facts, self.facts)
            self.assertEqual(answer.legacyreply['validation'], 'surface-check-passed')
            self.assertEqual(answer.legacyreply['context_status'], 'checked-signatures')

        def test_F02(self):
            # Same function/pattern line coordinates, non-ASCII before the body.
            self.assertIn('\n\nworker(', self.text)
            self.text = self.text.replace('\n\nworker(', '\n// café🌿\nworker(', 1).replace('\n','\r\n')
            self.path.write_bytes(self.text.encode())
            self.source_rows = [(str(self.path),str(self.path),self.text.encode())]
            self.provider_text = ('# café🌿\n'+self.provider_text).replace('\n','\r\n')
            self.provider_path.write_bytes(self.provider_text.encode())
            helper_text = '# unused café🌿 provider row\r\n'
            self.helper.write_bytes(helper_text.encode())
            self.provider_rows = [(str(self.provider_path),self.provider_text),(str(self.helper),helper_text)]
            self.interface['future']['unicode'] = 'café🌿'
            answer = self.inspect(); evidence = answer.evidence
            self.assertEqual(evidence.objects.source[0][2], self.text.encode())
            self.assertEqual(evidence.objects.provider[0][1], self.provider_text.encode())
            self.assertEqual(evidence.objects.provider[1][1], helper_text.encode())
            self.assertEqual(evidence.objects.interface, self.expected_objects()['interface'])
            self.assertEqual(evidence.observation_json, canonical(self.expected_observation(answer.legacyreply)))
            start,end = self.body_offsets()
            self.assertNotEqual(start, len(self.text[:start].encode()))
            self.assertEqual(evidence.observation['body_offsets'], [start,end])
            self.assertEqual(answer.legacyreply['body'], self.text[start:end])
            for name in ('source','provider','interface'):
                self.assertEqual(getattr(evidence.objects,name),self.expected_objects()[name])

        def test_F03(self):
            answer = self.inspect(); evidence = answer.evidence
            old_json, old_wire, objects = evidence.observation_json, evidence.worker_stdout, evidence.objects
            old_value = json.loads(old_json)
            answer.legacyreply['entry'] = 'mutated-entry'
            answer.legacyreply['context']['domains']['invented'] = [False,1]
            answer.facts['live'].append({'mutated':True})
            answer.request['source'] = '/mutated/source'
            answer.worker_result.stdout = b'mutated stdout'; answer.worker_result.stderr = b'mutated stderr'
            answer.worker_result.args.append('mutated argv')
            first = evidence.observation
            first['legacyreply']['context'].clear(); first['producer']['limits'].clear()
            first['expected_header']['runtime'].clear(); first['body_offsets'][0] = 0
            self.assertEqual(evidence.observation_json, old_json)
            self.assertEqual(evidence.observation, old_value)
            self.assertEqual(evidence.worker_stdout, old_wire)
            self.assertIs(evidence.objects, objects)
            for name in ('source','provider','interface'):
                self.assertEqual(getattr(objects,name),self.expected_objects()[name])
            with self.assertRaises(FrozenInstanceError): evidence.worker_stdout = b'changed'
            with self.assertRaises(FrozenInstanceError): objects.source = ()

        def test_F04(self):
            answer = self.inspect(); evidence = answer.evidence
            old = evidence.observation_json; expected = self.expected_objects()
            self.path.write_bytes(b'changed after completed observation')
            self.provider_path.write_bytes(b'changed provider after observation')
            self.helper.write_bytes(b'changed unused provider after observation')
            with ExitStack() as stack:
                for name in ('open','read_bytes','read_text','lstat','stat','resolve'):
                    stack.enter_context(patch.object(Path,name,side_effect=AssertionError('evidence reread forbidden')))
                stack.enter_context(patch('builtins.open',side_effect=AssertionError('evidence reopen forbidden')))
                stack.enter_context(patch.object(os,'open',side_effect=AssertionError('evidence descriptor read forbidden')))
                stack.enter_context(patch.object(base.Graph,'unchanged',side_effect=AssertionError('freshness refresh forbidden')))
                stack.enter_context(patch.object(self.query,'snapshot',side_effect=AssertionError('extra query forbidden')))
                stack.enter_context(patch.object(base.edit,'revision',side_effect=AssertionError('Git recomputation forbidden')))
                stack.enter_context(patch.object(base.custody_dependencies,'observe_objects',side_effect=AssertionError('extra objects forbidden')))
                self.assertEqual(evidence.observation_json, old)
                self.assertEqual(canonical(evidence.observation), old)
                for name in ('source','provider','interface'):
                    self.assertEqual(getattr(evidence.objects,name),expected[name])

        def test_F05(self):
            self.path.write_bytes(self.text.replace('return Err(Code(wide));','return Err(missing_code);').encode())
            answer = self.inspect()
            diagnostic = answer.legacyreply['diagnostic']
            self.assertEqual(diagnostic,dict(code='S_NAME',message='unbound name missing_code',
                                           line=21,column=45,source='lease_prefix.vive'))
            self.assertEqual(answer.legacyreply['context_status'],'unavailable-surface-check-failed')
            self.assertNotIn('context',answer.legacyreply)
            for name in ('evidence','facts','request','worker_result','dependencies'):
                self.assertIsNone(getattr(answer,name))
            self.assertEqual(self.snapshot.call_count,2)
            for mock in (self.objects,self.prepare,self.run_worker):mock.assert_not_called()
            self.assert_only_source_context_requested()

        def test_F06(self):
            def changed_interface():
                envelope = self.envelope(); envelope['interface']['future']['ordered'].reverse(); return envelope
            self.second_query = changed_interface
            with self.assertRaises(base.SnapshotUnavailable) as caught:self.inspect()
            self.assertEqual(caught.exception.reason,'provider-changed')
            self.snapshot.reset_mock(); self.second_query = None
            self.worker_hook = lambda:self.path.write_bytes((self.text+'\n').encode())
            with self.assertRaises(base.edit.EditError) as caught:self.inspect()
            self.assertEqual(caught.exception.code,'E_STALE')
            self.assertEqual(str(caught.exception),'Surface source changed during inspection')
            self.path.write_bytes(self.text.encode()); self.snapshot.reset_mock(); self.second_query = changed_interface
            with self.assertRaises(base.SnapshotUnavailable) as caught:self.inspect()
            self.assertEqual(caught.exception.reason,'provider-changed')
            self.path.write_bytes(self.text.encode()); self.snapshot.reset_mock(); self.worker_hook = None
            error = OSError('selected final query transport error')
            def unavailable():raise error
            self.second_query = unavailable
            with self.assertRaises(OSError) as caught:self.inspect()
            self.assertIs(caught.exception,error)

        def test_F07(self):
            acquired = []; actual_observe = self.objects._mock_wraps
            def recording(inspection):
                result = actual_observe(inspection); acquired.append(result); return result
            self.objects.side_effect = recording
            admitted = []
            self.worker_hook = lambda:admitted.append(self.raw_result.stdout)
            def final_observation():
                # A later mutation of the legacy mutable process record cannot
                # replace bytes frozen before the final provider observation.
                self.raw_result.stdout = b'changed during final observation'
                return self.envelope()
            self.second_query = final_observation
            answer = self.inspect(); evidence = answer.evidence
            self.assertIs(evidence.objects,acquired[0]); self.assertEqual(len(acquired),1)
            self.assertEqual(evidence.worker_stdout,admitted[0])
            self.assertEqual(self.events,['host-provider','checked-context','prepare-worker','worker','host-provider'])
            self.assertEqual(self.snapshot.call_count,2); self.assertEqual(self.objects.call_count,1)
            self.assertEqual(self.prepare.call_count,1); self.assertEqual(self.run_worker.call_count,1)
            self.assert_only_source_context_requested()
            base.SealedQuery.capture.assert_not_called()
            expected = self.expected_objects()
            self.assertEqual(base.edit.revision.call_count,6)
            calls = [call.args[0] for call in base.edit.revision.call_args_list]
            self.assertEqual(calls[0],self.text.encode())
            self.assertTrue(calls[1].startswith(b'vive-provider-bound-edit-v1\0'))
            self.assertEqual(calls[2:],[expected['source'][0][2],*[r[1] for r in expected['provider']],expected['interface'][0]])
            self.assertEqual(base.provider_snapshot.revision.call_count,2)
            pending = [evidence]
            while pending:
                value = pending.pop()
                if type(value) in (candidate.InspectionEvidence,base.custody_dependencies.DependencyObjects):
                    pending.extend(getattr(value,f.name) for f in fields(value))
                elif type(value) is tuple:pending.extend(value)
                else:self.assertIn(type(value),(bytes,str,int,bool,type(None)), 'live/mutable payload object')

        def test_F08(self):
            answer = self.inspect()
            self.assertEqual([f.name for f in fields(answer)],
                             ['legacyreply','facts','request','worker_result','provider','dependencies','evidence'])
            old_six = [getattr(answer,name) for name in ('legacyreply','facts','request','worker_result','provider','dependencies')]
            legacy_carrier = candidate.JoinedInspection(*old_six)
            self.assertIsNone(legacy_carrier.evidence)
            self.assertIs(answer.worker_result,self.raw_result)
            self.assertEqual(answer.dependencies.value,self.expected_dependencies())
            with patch.object(base.provider_snapshot,'capture',side_effect=lambda *args,**kwargs:
                              base.provider_snapshot.decode(self.provider_path,self.envelope())):
                ordinary = base.resource_edit.inspect(self.path,self.entry,self.provider_path,include_context=True)
            self.assertEqual(ordinary,answer.legacyreply)
            for key in ('evidence','facts','custody_basis','dependencies'):
                self.assertNotIn(key,ordinary)

    return EvidenceCases


def load_tests(loader, tests, pattern):
    """Discover only F01–F08; the original eleven remain in their own module."""
    from surface.tests.component import test_custody_inspection as base
    from surface.tools import custody_inspection
    cls = cases(base, custody_inspection)
    return loader.suiteClass(cls(name) for name in loader.getTestCaseNames(cls) if name in NAMES)


def main():
    """Replay the original no-process audit with the program and observer it qualified."""
    sys.path.insert(0, str(ROOT))
    from benchmarks.studies.defradb.fifo_build import git_archive
    from tempfile import TemporaryDirectory

    revision = '6ca5960d058167bbb29429ef31ee6636d33217d8'
    observer = Path(__file__).resolve().relative_to(ROOT)
    with TemporaryDirectory() as directory:
        root = Path(directory)
        git_archive(ROOT, revision, root, 'surface/compiler', 'surface/tools', str(observer),
                    'surface/tests/component/test_custody_inspection.py',
                    'surface/tests/context/scope-origins/captured/parser95df/positives')
        optimize = ['-' + 'O' * sys.flags.optimize] if sys.flags.optimize else []
        return subprocess.run([sys.executable, *optimize, root/observer, *sys.argv[1:]],
                              env={**os.environ, 'PYTHONPATH': str(root)}).returncode


if __name__ == '__main__':
    raise SystemExit(main())
