"""Pure protocol controls from the independently frozen18-group packet."""
from copy import deepcopy
from dataclasses import FrozenInstanceError
import json
import subprocess
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.tools.checked_snapshot import SnapshotUnavailable, decode_snapshot

ROOT=Path(__file__).resolve().parents[3]
ORACLE=json.loads((ROOT/'surface/tests/context/checked-snapshot/oracle.json').read_text())


class CompleteObservations(unittest.TestCase):
    def setUp(self):
        directory=tempfile.TemporaryDirectory(prefix='vive-snapshot-observations-')
        self.addCleanup(directory.cleanup)
        self.directory=Path(directory.name).resolve()
        def resolve(value):
            if type(value) is str: return value.replace('$FS',str(self.directory))
            if type(value) is dict: return {k:resolve(v) for k,v in value.items()}
            if type(value) is list: return [resolve(v) for v in value]
            return value
        self.packet=resolve(deepcopy(ORACLE))
        for row in self.packet['filesystem']:
            path=Path(row['path'])
            if row['kind']=='regular': path.write_text(row['text'],encoding='utf-8')
            else: path.symlink_to(row['target'])
        self.requested=self.packet['baseline']['requested']
        self.envelope=deepcopy(self.packet['baseline']['envelope'])
        no_process=patch('subprocess.Popen',side_effect=AssertionError('pure snapshot control launched a process'))
        no_process.start();self.addCleanup(no_process.stop)

    def case(self, identifier):
        return next(row for row in self.packet['cases'] if row['id']==identifier)

    def capture(self, envelope=None, requested=None, **limits):
        return decode_snapshot(self.requested if requested is None else requested,
                               self.envelope if envelope is None else envelope,**limits)

    def refuses(self, reason, operation):
        with self.assertRaises(SnapshotUnavailable) as error: operation()
        self.assertEqual(error.exception.reason,reason)

    def patch_case(self, case, envelope, which='final_patch'):
        patch=case[which];parts=patch['pointer'].split('/')[1:];target=envelope
        for key in parts[:-1]: target=target[int(key)] if type(target) is list else target[key]
        key=int(parts[-1]) if type(target) is list else parts[-1]
        target[key]=deepcopy(patch['value'])

    def test_S01_complete_capture_preserves_literals_and_returns_fresh_copies(self):
        observation=self.capture();observation.check_bytes()
        self.assertEqual(observation.interface,self.envelope['interface'])
        self.assertEqual(observation.sources,tuple(tuple(r) for r in self.envelope['sources']))
        self.assertEqual([r[0] for r in observation.sources],self.packet['baseline']['expected_canonical_sources'])
        self.assertIsNot(observation.interface,observation.interface)
        self.assertFalse(hasattr(observation,'custody_basis'))

    def test_S02_repeat_ignores_only_object_insertion_order(self):
        def reverse(value):
            if type(value) is dict:return {k:reverse(value[k]) for k in reversed(value)}
            if type(value) is list:return [reverse(x) for x in value]
            return value
        before=self.capture();after=self.capture(reverse(self.envelope))
        self.assertIsNone(before.require_same(after))
        self.assertEqual(before._interface_bytes,after._interface_bytes)

    def test_S03_offered_and_returned_mutations_cannot_rewrite_baseline(self):
        original=deepcopy(self.envelope);before=self.capture()
        self.envelope['sources'][0][1]='# caller changed its list\n'
        self.envelope['interface']['procedures'][0]['formals'][0]['ok']=False
        returned=before.interface;returned['x-observation']['ordered'][0]='rewritten'
        self.assertEqual(before.interface,original['interface'])
        self.assertEqual(before.sources,tuple(tuple(r) for r in original['sources']))
        with self.assertRaises((FrozenInstanceError,AttributeError)):before._interface_bytes=b'changed'
        with self.assertRaises(TypeError):before._interface_bytes[0]=0
        before.require_same(self.capture(original))
        changed=deepcopy(original);changed['interface']=self.envelope['interface']
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S04_root_bytes_change(self):
        before=self.capture();path=self.directory/'provider.vive'
        path.write_bytes(path.read_bytes()+b'# changed\n')
        self.refuses('provider-changed',before.check_bytes)

    def test_S05_original_helper_bytes_change(self):
        before=self.capture();path=self.directory/'dep-a.vive'
        path.write_bytes(path.read_bytes()+b'# changed\n')
        self.refuses('provider-changed',before.check_bytes)

    def test_S06_equal_byte_requested_root_retarget(self):
        before=self.capture();path=Path(self.requested);path.unlink();path.symlink_to('provider-copy.vive')
        self.refuses('provider-changed',before.check_bytes)

    def test_S07_equal_byte_import_retarget_requires_new_loader_observation(self):
        before=self.capture();path=self.directory/'helper.vive';path.unlink();path.symlink_to('dep-b.vive')
        before.check_bytes()  # Deliberately cannot re-resolve this import edge.
        changed=deepcopy(self.envelope);self.patch_case(self.case('S07'),changed)
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S08_unselected_public_declaration_marker_changes(self):
        before=self.capture();changed=deepcopy(self.envelope);self.patch_case(self.case('S08'),changed)
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S09_unknown_nested_metadata_changes(self):
        before=self.capture();changed=deepcopy(self.envelope);self.patch_case(self.case('S09'),changed)
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S10_true_differs_from_integer_one_despite_python_dict_equality(self):
        before=self.capture();changed=deepcopy(self.envelope);self.patch_case(self.case('S10'),changed)
        after=self.capture(changed)
        self.assertEqual(before.interface,after.interface)  # Unsafe comparison would miss it.
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S11_interface_list_order_is_preserved(self):
        before=self.capture();changed=deepcopy(self.envelope);changed['interface']['procedures'].reverse()
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S12_dependency_order_is_preserved_with_entry_first(self):
        before=self.capture();changed=deepcopy(self.envelope)
        changed['sources'][1],changed['sources'][2]=changed['sources'][2],changed['sources'][1]
        after=self.capture(changed)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S13_boolean_version_is_not_integer_one(self):
        changed=deepcopy(self.envelope);self.patch_case(self.case('S13'),changed,'initial_patch')
        self.refuses('snapshot-schema',lambda:self.capture(changed))

    def test_S14_duplicate_canonical_sources_refuse(self):
        changed=deepcopy(self.envelope);changed['sources'].append(deepcopy(changed['sources'][1]))
        self.refuses('snapshot-schema',lambda:self.capture(changed))

    def test_S15_noncanonical_spelling_is_not_silently_normalized(self):
        changed=deepcopy(self.envelope);self.patch_case(self.case('S15'),changed,'initial_patch')
        self.assertIn('/./',changed['sources'][1][0])
        self.refuses('snapshot-schema',lambda:self.capture(changed))

    def test_S16_wrong_interface_envelope_refuses(self):
        changed=deepcopy(self.envelope);self.patch_case(self.case('S16'),changed,'initial_patch')
        self.refuses('snapshot-schema',lambda:self.capture(changed))

    def test_S17_source_count_boundary(self):
        self.capture(max_files=3)
        self.refuses('snapshot-budget',lambda:self.capture(max_files=2))

    def test_S18_exact_utf8_bytes_are_not_codepoints(self):
        case=self.case('S18');fixture=case['fixture'];path=Path(fixture['requested'])
        path.write_text(fixture['regular_file_text'],encoding='utf-8')
        self.assertEqual(len(path.read_bytes()),case['literal_utf8_source_bytes'])
        self.capture(fixture['envelope'],fixture['requested'],max_bytes=5)
        self.refuses('snapshot-budget',lambda:self.capture(fixture['envelope'],fixture['requested'],max_bytes=4))


class SnapshotReviewControls(unittest.TestCase):
    def setUp(self):
        directory=tempfile.TemporaryDirectory(prefix='vive-snapshot-review-')
        self.addCleanup(directory.cleanup)
        self.directory=Path(directory.name).resolve()
        self.path=self.directory/'provider.vive';self.path.write_text('# source\n',encoding='utf-8')
        self.envelope=dict(version=1,entry=str(self.path),sources=[[str(self.path),'# source\n']],
                           interface=dict(procedures=[],nominals=[]))

    def refuses(self,reason,operation):
        with self.assertRaises(SnapshotUnavailable) as error:operation()
        self.assertEqual(error.exception.reason,reason)

    def test_S19_fractional_metadata_refuses_without_hiding_exact_integer_changes(self):
        from surface.tools.sealed_query import _json
        left=b'{"procedures":[],"nominals":[],"future":0.10000000000000001}'
        right=b'{"procedures":[],"nominals":[],"future":0.1}'
        self.assertEqual(_json(left),_json(right))  # Generic transport already rounded.
        for interface in (_json(left),_json(right),dict(procedures=[],nominals=[],future=1.0)):
            envelope=deepcopy(self.envelope);envelope['interface']=interface
            self.refuses('snapshot-profile',lambda:decode_snapshot(self.path,envelope))
        exact=deepcopy(self.envelope);exact['interface']['future']=1152921504606846977
        before=decode_snapshot(self.path,exact)
        self.assertEqual(before.interface['future'],1152921504606846977)
        exact['interface']['future']=1152921504606846978
        after=decode_snapshot(self.path,exact)
        self.refuses('provider-changed',lambda:before.require_same(after))

    def test_S20_regular_to_fifo_change_refuses_in_an_isolated_bounded_child(self):
        code='''import json,os,sys
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from surface.tools.checked_snapshot import SnapshotUnavailable,decode_snapshot
p=Path(sys.argv[2]);text=p.read_text()
value=decode_snapshot(p,dict(version=1,entry=str(p),sources=[[str(p),text]],interface=dict(procedures=[],nominals=[])))
p.unlink();os.mkfifo(p)
try:value.check_bytes()
except SnapshotUnavailable as error:print(json.dumps(dict(reason=error.reason)))
else:raise RuntimeError('FIFO replacement was accepted')
'''
        flags=['-O'] if sys.flags.optimize else []
        result=subprocess.run([sys.executable,'-I','-S','-B',*flags,'-c',code,str(ROOT),str(self.path)],
                              capture_output=True,timeout=2)
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertEqual(result.stderr,b'')
        self.assertEqual(json.loads(result.stdout),dict(reason='provider-changed'))

    def test_S21_symlink_loop_and_nul_paths_have_named_refusals(self):
        loop=self.directory/'loop.vive';loop.symlink_to(loop.name)
        self.refuses('provider-changed',lambda:decode_snapshot(loop,self.envelope))
        changed=deepcopy(self.envelope);changed['entry']=str(loop);changed['sources'][0][0]=str(loop)
        self.refuses('provider-changed',lambda:decode_snapshot(loop,changed))
        for location in ('requested','entry','source'):
            changed=deepcopy(self.envelope);requested=self.path
            if location=='requested':requested=str(self.path)+'\0'
            elif location=='entry':changed['entry']=str(self.path)+'\0'
            else:changed['sources'][0][0]=str(self.path)+'\0'
            with self.subTest(location=location):
                self.refuses('snapshot-schema',lambda:decode_snapshot(requested,changed))
