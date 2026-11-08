# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent pre-implementation tests; no real Git or language admission.

The literal responses stand for a trusted Git primitive, not actual blob hashes.
Their use in factory expectations detects any forbidden local rehashing.
"""
from copy import deepcopy
from dataclasses import FrozenInstanceError, replace
from pathlib import Path
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

from surface.compiler.profiles import SourceProfile
from surface.tools import custody_dependencies as subject, edit


ENTRY = Path('/owned/canonical/client.vive')
SOURCE = b'module client;\r\n# UTF8 \xc3\xa9\r\n'
HELPER = b'module helper;\n# unused source body\n'
PROVIDER = '/owned/core/provider.vive'
PROVIDER_TEXT = 'import helper.vive\r\n# UTF8 é\r\n'
PROVIDER_UNUSED = '# unused provider source\n'
INTERFACE = dict(procedures=[], nominals=[], future=dict(flag=True, ordered=[3, 1]))
INTERFACE_BYTES = b'{"future":{"flag":true,"ordered":[3,1]},"nominals":[],"procedures":[]}'
RESPONSES = ('1'*40, '2'*40, '3'*40, '4'*40, '5'*40)
EXPECTED_CALLS = (SOURCE, HELPER, PROVIDER_TEXT.encode('utf-8'), PROVIDER_UNUSED.encode('utf-8'), INTERFACE_BYTES)


def inspection():
    graph = NS(entry=ENTRY, requested_entry=Path('/owned/by-name/client.vive'), source_profile=SourceProfile.READONLY_BYTES,
        trace_authored_origins=False, files={ENTRY:(ENTRY, SOURCE),
            ENTRY.parent/'helper.vive':(ENTRY.parent/'deps/helper.vive', HELPER)})
    provider = NS(requested=Path('/owned/core-alias.vive'), entry=PROVIDER,
        sources=((PROVIDER, PROVIDER_TEXT),('/owned/core/helper.vive', PROVIDER_UNUSED)), interface=deepcopy(INTERFACE))
    return NS(reply=dict(validation='surface-check-passed'), graph=graph,
        root=NS(path=ENTRY, text=SOURCE.decode('utf-8')), provider=provider,
        checked_source_profile='control')


def request():
    return dict(schema='internal-captured-bridge-request/1', source='/owned/by-name/client.vive',
        provider='/owned/core-alias.vive', artifact='/selected/query.elf', build_record='/selected/build.json',
        selection=dict(function=1,function_span=[3,1,3,7],statement=2,head_span=[4,1,4,4]))


def producer():
    # The producer is already trusted caller data. This unit tests its transport,
    # not a full external capsule approval or any independent expected facts.
    return dict(capture=dict(selected='independent test producer'), limits=dict(max_bindings=32), trust='selected trust boundary',
        query=dict(artifact_blob='a'*40,artifact_bytes=123,build_record_blob='b'*40,
            historical_build='c'*40,historical_Core_tree='d'*40,checked_queries=2,authority='selected query'))


class GitOwnedObjects(unittest.TestCase):
    def setUp(self):
        self.observed=inspection()
        for target in ('subprocess.Popen','subprocess.run','subprocess.check_output','os.open',
                       'pathlib.Path.open','pathlib.Path.resolve'):
            guard=patch(target,side_effect=AssertionError('forbidden effect: '+target))
            guard.start();self.addCleanup(guard.stop)

    def expected_objects(self):
        return subject.DependencyObjects(
            source=((str(ENTRY),str(ENTRY),SOURCE,RESPONSES[0]),
                    (str(ENTRY.parent/'helper.vive'),str(ENTRY.parent/'deps/helper.vive'),HELPER,RESPONSES[1])),
            provider=((PROVIDER,PROVIDER_TEXT.encode('utf-8'),RESPONSES[2]),
                      ('/owned/core/helper.vive',PROVIDER_UNUSED.encode('utf-8'),RESPONSES[3])),
            interface=(INTERFACE_BYTES,RESPONSES[4]))

    def observe(self, callback=None):
        calls=[]
        def revision(raw):
            self.assertIs(type(raw),bytes)
            index=len(calls);calls.append(raw)
            if callback is not None:callback(index)
            return RESPONSES[index]
        with patch.object(edit,'revision',side_effect=revision):
            result=subject.observe_objects(self.observed)
        self.assertEqual(calls,list(EXPECTED_CALLS))
        return result

    def build(self, objects=None):
        with patch.object(edit,'revision',side_effect=AssertionError('pure factory invoked Git')):
            return subject.expected_dependencies(self.observed,request(),producer=producer(),
                objects=self.expected_objects() if objects is None else objects)

    def refuses(self, reason, operation):
        with self.assertRaises(subject.DependencyError) as caught:operation()
        self.assertEqual(caught.exception.reason,reason)

    def test_O01_exact_call_sequence_and_full_owned_tuples(self):
        objects=self.observe()
        self.assertEqual(objects,self.expected_objects())
        self.assertIs(type(objects.source),tuple);self.assertIs(type(objects.provider),tuple)
        self.assertIs(type(objects.interface),tuple)
        value=self.build(objects).value
        self.assertEqual([row['blob'] for row in value['source']['files']],list(RESPONSES[:2]))
        self.assertEqual([row['blob'] for row in value['provider']['files']],list(RESPONSES[2:4]))
        self.assertEqual((value['provider']['interface_blob'],value['provider']['interface_bytes']),
                         (RESPONSES[4],len(INTERFACE_BYTES)))

    def test_O02_all_paths_and_bytes_snapshotted_before_first_Git_call(self):
        def mutation(index):
            if index==0:
                self.observed.graph.files={ENTRY:(Path('/changed/source.vive'),b'changed Source')}
                self.observed.root.text='changed Source'
                self.observed.provider.sources=(('/changed/provider.vive','changed provider'),)
                self.observed.provider.interface['future']['flag']=1
                self.observed.provider.interface['future']['ordered'].reverse()
        objects=self.observe(mutation)
        self.assertEqual(objects,self.expected_objects())
        self.refuses('source-identities',lambda:self.build(objects))
        self.observed=inspection()
        self.assertEqual(self.build(objects).value['provider']['interface_blob'],RESPONSES[4])

    def test_O03_source_failure_refuses_before_Git(self):
        for validation in ('surface-check-failed',None,True):
            with self.subTest(validation=validation),patch.object(edit,'revision',side_effect=AssertionError('Git before source success')) as git:
                self.observed.reply['validation']=validation
                self.refuses('source-check',lambda:subject.observe_objects(self.observed))
                git.assert_not_called()

    def test_O04_malformed_Git_ids_refuse_in_observer_and_factory(self):
        for invalid in (False,1,None,b'1'*40,'','f'*39,'g'*40,'A'*40):
            with self.subTest(invalid=invalid):
                with patch.object(edit,'revision',return_value=invalid):
                    self.refuses('git-object',lambda:subject.observe_objects(self.observed))
                valid=self.expected_objects()
                row=valid.source[0]
                malformed=replace(valid,source=((*row[:-1],invalid),*valid.source[1:]))
                self.refuses('git-object',lambda:self.build(malformed))
                malformed=replace(valid,provider=((*valid.provider[0][:-1],invalid),*valid.provider[1:]))
                self.refuses('git-object',lambda:self.build(malformed))
                self.refuses('git-object',lambda:self.build(replace(valid,interface=(INTERFACE_BYTES,invalid))))

    def test_O05_current_snapshot_mismatches_refuse_without_Git(self):
        # Each fault begins with the same unchanged positive, not a response-
        # derived record. Source root text is updated along with root raw bytes
        # where appropriate so a root-text inconsistency is not the substitute.
        faults=(
            ('source-identities','source-bytes'),('source-identities','source-path'),
            ('source-identities','source-order'),('source-identities','source-membership'),
            ('provider-identities','provider-bytes'),('provider-identities','provider-path'),
            ('provider-identities','provider-order'),('provider-identities','provider-membership'),
            ('interface-identities','interface-bool-int'),('interface-identities','interface-order'),
            ('interface-identities','interface-unknown'))
        for reason,fault in faults:
            with self.subTest(fault=fault):
                self.observed=inspection();objects=self.expected_objects();self.build(objects)
                graph=self.observed.graph;provider=self.observed.provider
                if fault=='source-bytes':
                    graph.files[ENTRY]=(ENTRY,SOURCE+b' ');self.observed.root.text=(SOURCE+b' ').decode('utf-8')
                elif fault=='source-path':graph.files[ENTRY]=(Path('/changed/source.vive'),SOURCE)
                elif fault=='source-order':graph.files=dict(reversed(tuple(graph.files.items())))
                elif fault=='source-membership':graph.files.pop(ENTRY.parent/'helper.vive')
                elif fault=='provider-bytes':provider.sources=((PROVIDER,PROVIDER_TEXT+' '),*provider.sources[1:])
                elif fault=='provider-path':provider.sources=(('/changed/provider.vive',PROVIDER_TEXT),*provider.sources[1:])
                elif fault=='provider-order':provider.sources=tuple(reversed(provider.sources))
                elif fault=='provider-membership':provider.sources=provider.sources[:1]
                elif fault=='interface-bool-int':provider.interface['future']['flag']=1
                elif fault=='interface-order':provider.interface['future']['ordered'].reverse()
                else:provider.interface['future']['unselected']={'unused':True}
                self.refuses(reason,lambda:self.build(objects))

    def test_O06_independent_objects_and_expectation_copy_isolation(self):
        first=self.observe();second=self.observe()
        self.assertEqual(first,second);self.assertIsNot(first,second)
        with self.assertRaises((FrozenInstanceError,AttributeError,TypeError)):first.source=()
        before=deepcopy(first);expectation=self.build(first);value=expectation.value
        value['source']['files'].clear();value['provider']['files'][0]['blob']='mutated'
        self.observed.graph.files.clear();self.observed.provider.interface.clear()
        self.assertEqual(first,before)
        self.assertEqual(len(expectation.value['source']['files']),2)
        self.assertEqual(expectation.value['provider']['files'][0]['blob'],RESPONSES[2])


if __name__=='__main__':unittest.main()
