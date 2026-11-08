# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Maintained pure capsule controls; guarded standalone mode is opt-in."""
import argparse
from contextlib import ExitStack
from copy import deepcopy
from dataclasses import dataclass, replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from types import ModuleType
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CODEC = (26747,'67f802837c1796ba750d0fc841b55d88ea04ee2a')
HELPERS = (
    ('surface.tools.custody_format','surface/tools/custody_format.py',8224,'96b86103cce856ae6860ed24e6e19d398914dcd2'),
    ('surface.tools.custody_observation','surface/tools/custody_observation.py',14288,'ecb1c7df56a19373bb27d6e88a18bc6ac7064d76'),
    ('surface.tools.focused_delivery','surface/tools/focused_delivery.py',16854,'be91851cc95742f6e287311d668905ac38666c84'),
)
DATA_INDEX = (2020,'392eec8145f6f6dec7092e3367840fce0d787a0d')
DATA = ROOT/'surface/tests/context/custody-capsule'
DENIED = dict(process=0, source=0, network=0, filesystem=0)
CHECKS = []
GUARD_IO = False


def canon(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()


def gid(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def reference(raw):
    return dict(algorithm='sha256',digest=hashlib.sha256(raw).hexdigest(),bytes=len(raw))


def blocked(kind):
    def refuse(*args,**kwargs):
        DENIED[kind]+=1
        raise AssertionError('forbidden real '+kind+' effect')
    return refuse


def audit(event,args):
    kind = ('process' if event.startswith(('subprocess.','os.exec','os.spawn','os.fork')) else
            'network' if event.startswith('socket.') else
            'source' if event=='import' and (args[0]=='surface.compiler' or args[0].startswith('surface.compiler.')) else None)
    if GUARD_IO and (event=='open' or event in ('os.mkdir','os.remove','os.rmdir','os.rename','os.chmod','os.link','os.symlink')):
        kind='filesystem'
    if kind:blocked(kind)()


@dataclass(frozen=True)
class Objects:
    source: tuple
    provider: tuple
    interface: tuple


@dataclass(frozen=True)
class Evidence:
    objects: Objects
    observation_json: bytes
    worker_stdout: bytes


def make_evidence(record,wire):
    objects=record['objects']
    return Evidence(Objects(tuple((a,b,t.encode(),i) for a,b,t,i in objects['source']),
        tuple((a,t.encode(),i) for a,t,i in objects['provider']),
        (canon(objects['interface'][0]),objects['interface'][1])),canon(record['observation']),wire)


def altered_evidence(base,wire,change):
    record=deepcopy(base);change(record)
    return make_evidence(record,wire)


def expected(record,wire):
    # Independent contract assembly; compact facts always come from sealed F.
    record=deepcopy(record);record['original_wire']=reference(wire)
    raw=canon(record)+b'\n'
    return raw,dict(schema='custody-owned-capsule/0',scope=record['scope'],**reference(raw))


class Store:
    """Trusted simulated-sync adapter; never evidence of actual disk sync."""
    def __init__(self,raw_store,fault=None):
        self.memory=raw_store;self.fault=fault;self.events=[]
        self.durability_confirmed=True
        self.durability_status='published-fsync-confirmed-on-this-host'
        self.durability_error=None
        self.cause=OSError('selected fake '+str(fault))

    @property
    def max_objects(self):return self.memory.max_objects
    @property
    def max_bytes(self):return self.memory.max_bytes

    def begin(self):
        self.events.append('begin');owner=self;raw=self.memory.begin()
        class Transaction:
            def write_wire(self,digest,value):
                owner.events.append('write-wire')
                if owner.fault=='write':raise owner.cause
                raw.write_wire(digest,value)
            def write_receipt(self,digest,value):
                owner.events.append('write-record');raw.write_receipt(digest,value)
            def read_wire(self,digest):
                owner.events.append('staged-wire')
                return b'changed staged W' if owner.fault=='staged-wire' else raw.read_wire(digest)
            def read_receipt(self,digest):
                owner.events.append('staged-record')
                return b'changed staged R' if owner.fault=='staged-record' else raw.read_receipt(digest)
        tx=Transaction();tx.raw=raw;return tx

    def commit(self,transaction):
        self.events.append('commit')
        if self.fault=='commit':raise self.cause
        self.memory.commit(transaction.raw)
        if self.fault=='sync':
            self.durability_confirmed=False
            self.durability_status='published-durability-unconfirmed'
            self.durability_error=dict(type='OSError',message=str(self.cause),errno=5)
        if self.fault=='bool-sync':self.durability_confirmed=1
        if self.fault=='wrong-status':self.durability_status='unconfirmed'
        if self.fault=='missing-sync':
            del self.durability_confirmed;del self.durability_status

    def read_wire(self,digest):
        self.events.append('committed-wire')
        if self.fault=='committed-wire':raise KeyError(digest)
        return self.memory.read_wire(digest)

    def read_receipt(self,digest):
        self.events.append('committed-record')
        if self.fault=='committed-record':raise KeyError(digest)
        return self.memory.read_receipt(digest)


def build_tests(codec,delivery,fmt,fixtures):
    class CapsuleCases(unittest.TestCase):
        def _callTestMethod(self,method):
            # Guard the method/property/adapter calls, then allow unittest to
            # retain complete source-backed diagnostics after a first failure.
            global GUARD_IO
            before=GUARD_IO;GUARD_IO=True
            try:
                with ExitStack() as stack:
                    for name in ('stat','lstat','readlink','open'):
                        stack.enter_context(patch.object(os,name,side_effect=blocked('filesystem')))
                    stack.enter_context(patch.object(Path,'resolve',side_effect=blocked('filesystem')))
                    return super()._callTestMethod(method)
            finally:GUARD_IO=before

        def setUp(self):
            self.row,self.wire,self.focus=deepcopy(fixtures[0][0]),fixtures[0][1],fixtures[0][2]
            self.scope,self.presenter=self.row['scope'],self.row['presenter']
            self.evidence=make_evidence(self.row,self.wire)

        def prepare(self,evidence=None,scope=None,presenter=None):
            return codec.prepare(self.evidence if evidence is None else evidence,
                scope=self.scope if scope is None else scope,presenter=self.presenter if presenter is None else presenter)

        def refusal(self,label,phase,reason,action,cause=None):
            with self.assertRaises(codec.CapsuleUnavailable) as caught:action()
            self.assertEqual((caught.exception.phase,caught.exception.reason),(phase,reason))
            if cause is not None:
                chain=[];error=caught.exception
                while error is not None and error not in chain:chain.append(error);error=error.__cause__
                self.assertIn(cause,chain)
            CHECKS.append(dict(id=label,outcome='refused',phase=phase,reason=reason))
            return caught.exception

        def store(self,fault=None,**limits):return Store(delivery.MemoryStore(**limits),fault)

        def publish(self,prepared=None,store=None,scope=None):
            prepared=self.prepare() if prepared is None else prepared
            store=self.store() if store is None else store
            value=codec.publish(prepared,store,scope=self.scope if scope is None else scope)
            store.events.append('focus-returned')
            return value,store

        def test_C01(self):
            for row,wire,focus in fixtures:
                with self.subTest(scope=row['scope']):
                    evidence=make_evidence(row,wire)
                    prepared=codec.prepare(evidence,scope=row['scope'],presenter=row['presenter'])
                    raw,ref=expected(row,wire)
                    self.assertEqual((prepared.capsule,prepared.wire,prepared.focus),(raw,wire,focus))
                    self.assertEqual(prepared.reference,ref)
                    changed=prepared.reference;changed['digest']='0'*64
                    self.assertEqual(prepared.reference,ref)
                    store=self.store();self.assertEqual(codec.publish(prepared,store,scope=row['scope']),focus)
                    retained=codec.lookup(ref,store,scope=row['scope'])
                    self.assertEqual((retained.capsule,retained.wire),(raw,wire))
                    first=retained.value;self.assertEqual(canon(first),canon(row))
                    first['objects']['interface'][0].clear()
                    self.assertEqual(canon(retained.value),canon(row))
                    CHECKS.append(dict(id=row['scope'],outcome='lossless-data-success'))
            # Equivalent JSON whitespace is retained as a different exact W.
            spaced=json.dumps(json.loads(self.wire),sort_keys=True,ensure_ascii=False,separators=(', ',': ')).encode()+b'\n'
            self.assertLessEqual(len(spaced),16384)
            prepared=self.prepare(replace(self.evidence,worker_stdout=spaced))
            raw,ref=expected(self.row,spaced)
            self.assertEqual((prepared.capsule,prepared.wire,prepared.reference),(raw,spaced,ref))
            focused=json.loads(self.focus);focused['capsule']=ref
            self.assertEqual(prepared.focus,canon(focused)+b'\n')

        def test_C02(self):
            # Opaque IDs are not reauthenticated here; this coherent offered
            # comment change is historical data, never proof of prior execution.
            offered=deepcopy(self.row)
            before=offered['objects']['source'][0][2]
            offered['objects']['source'][0][2]=before.replace('café','cafè',1)
            self.assertEqual(len(before.encode()),len(offered['objects']['source'][0][2].encode()))
            prepared=self.prepare(make_evidence(offered,self.wire))
            raw,ref=expected(offered,self.wire)
            self.assertEqual((prepared.capsule,prepared.reference),(raw,ref))
            focus=json.loads(prepared.focus)
            self.assertEqual(focus['status'],'observation-only');self.assertIs(focus['public_basis'],False)
            self.assertEqual(focus['core_admission'],'not-run')
            self.assertEqual(focus['capsule'],ref)
            self.assertNotIn('custody_basis',focus);self.assertNotIn('execution_approved',focus)
            CHECKS.append(dict(id='C02-coherent-offer',outcome='historical-data-only'))

        def test_C03(self):
            self.refusal('no-completed-evidence','precondition','record',
                lambda:codec.prepare(None,scope=self.scope,presenter=self.presenter))
            # Real S_NAME/final-drift precedence is covered by unchanged join
            # cases/F05/F06; no codec call is fabricated as a Source execution.
            CHECKS.append(dict(id='C03-upstream',outcome='delegated-to-existing-join-controls'))

        def test_C04(self):
            row=deepcopy(self.row);row['observation']['legacyreply']['retained_padding']=''
            empty,_=expected(row,self.wire)
            row['observation']['legacyreply']['retained_padding']='x'*(32768-len(empty))
            prepared=self.prepare(make_evidence(row,self.wire));raw,ref=expected(row,self.wire)
            self.assertEqual(len(raw),32768);self.assertEqual(prepared.capsule,raw)
            self.assertEqual(prepared.reference,ref);self.assertEqual(json.loads(prepared.focus)['capsule'],ref)
            row['observation']['legacyreply']['retained_padding']+='x'
            self.refusal('N13-capsule-over','format','budget',lambda:self.prepare(make_evidence(row,self.wire)))
            at=self.wire[:-1]+b' '*(16384-len(self.wire))+b'\n'
            self.assertEqual(len(at),16384)
            prepared=self.prepare(replace(self.evidence,worker_stdout=at));self.assertEqual(prepared.wire,at)
            self.refusal('N12-wire-over','precondition','budget',lambda:self.prepare(replace(self.evidence,worker_stdout=at[:-1]+b' \n')))
            large=deepcopy(self.row)
            large['objects']['interface'][0]['large_retained_metadata']='x'*32768
            w=json.loads(self.wire)
            w['result']['dependencies']['provider']['interface_bytes']=len(canon(large['objects']['interface'][0]))
            self.refusal('large-ordinary-interface','format','budget',lambda:self.prepare(make_evidence(large,canon(w)+b'\n')))
            # Qualified generic integer-JSON frame only, not an attainable F.
            frame={'padding':''};padding=16384-len(canon(frame))-1;frame['padding']='x'*padding
            self.assertEqual(len(delivery.frame(frame,16384,'format','focus-budget')),16384)
            frame['padding']+='x'
            with self.assertRaises(delivery.DeliveryUnavailable):delivery.frame(frame,16384,'format','focus-budget')
            CHECKS.append(dict(id='focus16384-boundary',outcome='framing-primitive-only'))
            for limits in (dict(max_bytes=1048577),dict(max_objects=129)):
                self.refusal('overdeclared-store-limit','store','store-write',lambda limits=limits:self.publish(store=self.store(**limits)))
            for declared in ((True,1048576),(128,True)):
                store=self.store();store.memory._limits=declared
                self.refusal('boolean-store-limit','store','store-write',lambda:codec.publish(self.prepare(),store,scope=self.scope))
            # Generic raw-store capacity controls; spacer bytes are not called
            # valid capsules or observations. No eviction is permitted.
            prepared=self.prepare();pair_size=len(prepared.capsule)+len(prepared.wire)
            for overflow in (0,1):
                store=self.store();remaining=1048576-pair_size+overflow;index=0
                while remaining:
                    size=min(32768,remaining);prefix=('raw-spacer-%d:'%index).encode()
                    raw=(prefix+b'x'*size)[:size]
                    store.memory._receipts[reference(raw)['digest']]=raw
                    remaining-=size;index+=1
                before=dict(store.memory._receipts)
                if overflow:
                    self.refusal('raw-aggregate-first-over','store','store-commit',lambda:codec.publish(prepared,store,scope=self.scope))
                    self.assertEqual(store.memory._receipts,before)
                else:
                    codec.publish(prepared,store,scope=self.scope)
                    self.assertEqual(sum(map(len,store.memory._wires.values()))+sum(map(len,store.memory._receipts.values())),1048576)
            for overflow in (0,1):
                store=self.store()
                for i in range(126+overflow):
                    raw=('raw-object-%d'%i).encode();store.memory._wires[reference(raw)['digest']]=raw
                before=dict(store.memory._wires)
                if overflow:
                    self.refusal('raw-object-first-over','store','store-commit',lambda:codec.publish(prepared,store,scope=self.scope))
                    self.assertEqual(store.memory._wires,before)
                else:
                    codec.publish(prepared,store,scope=self.scope)
                    self.assertEqual(len(store.memory._wires)+len(store.memory._receipts),128)
            CHECKS.append(dict(id='raw-store-limits',outcome='raw-storage-capacity-only'))

        def test_C05(self):
            for fault in ('tag','roundtrip'):
                facts=json.loads(self.wire)['result']['facts']
                with ExitStack() as stack:
                    if fault=='tag':stack.enter_context(patch.object(fmt,'encode',return_value=dict(format='custody-facts-expanded/0',v=facts)))
                    else:
                        bad=deepcopy(facts);bad['domains']['Byte'][1]=62
                        stack.enter_context(patch.object(fmt,'decode',return_value=bad))
                    self.refusal('N14-format-'+fault,'format','format',self.prepare)
            for bad in (self.wire[:-1],self.wire+b'\n',b'\xff\n',b'{"status":0,"status":1}\n'):
                self.refusal('wire-profile','precondition','record',lambda bad=bad:self.prepare(replace(self.evidence,worker_stdout=bad)))
            for literal in (b'43.0',b'NaN'):
                bad=self.wire.replace(b'"configured_members":43',b'"configured_members":'+literal,1)
                self.assertNotEqual(bad,self.wire)
                self.refusal('integer-json-profile','precondition','record',lambda bad=bad:self.prepare(replace(self.evidence,worker_stdout=bad)))
            for value in (2**4096,):
                w=json.loads(self.wire);w['result']['facts']['domains']['Byte'][1]=value
                self.refusal('integer-value-budget','precondition','budget',lambda w=w:self.prepare(replace(self.evidence,worker_stdout=canon(w)+b'\n')))
            deep='leaf'
            for _ in range(40):deep={'depth':deep}
            obs=json.loads(self.evidence.observation_json);obs['legacyreply']['retained_deep']=deep
            self.refusal('json-depth-budget','precondition','budget',lambda:self.prepare(replace(self.evidence,observation_json=canon(obs))))
            obs=json.loads(self.evidence.observation_json);obs['legacyreply']['retained_many']=[0]*8193
            self.refusal('json-value-budget','precondition','budget',lambda:self.prepare(replace(self.evidence,observation_json=canon(obs))))

        def test_C06(self):
            prepared=self.prepare();value,store=self.publish(prepared)
            events=store.events;commit=events.index('commit');success=events.index('focus-returned')
            for name in ('write-wire','write-record','staged-wire','staged-record'):self.assertLess(events.index(name),commit)
            for name in ('committed-wire','committed-record'):
                self.assertTrue(any(commit<i<success for i,event in enumerate(events) if event==name))
            self.assertIs(store.durability_confirmed,True)
            for fault,reason in [('write','store-write'),('staged-wire','store-readback'),('staged-record','store-readback'),
                    ('commit','store-commit'),('committed-wire','store-readback'),('committed-record','store-readback'),
                    ('sync','durability-unconfirmed'),('bool-sync','durability-unconfirmed'),
                    ('wrong-status','durability-unconfirmed'),('missing-sync','durability-unconfirmed')]:
                store=self.store(fault)
                cause=store.cause if fault in ('write','commit') else None
                self.refusal('publication-'+fault,'store',reason,lambda:codec.publish(prepared,store,scope=self.scope),cause)
                self.assertNotIn('focus-returned',store.events)
                if fault=='sync':
                    self.assertEqual(store.durability_status,'published-durability-unconfirmed')
                    self.assertEqual(store.durability_error['message'],str(store.cause))
                    store.fault=None
                    self.assertEqual(codec.lookup(prepared.reference,store,scope=self.scope).capsule,prepared.capsule)

        def test_C07(self):
            prepared=self.prepare();_,store=self.publish(prepared)
            ref=prepared.reference
            self.refusal('N15-bool-count','lookup','record',lambda:codec.lookup({**ref,'bytes':True},store,scope=self.scope))
            self.refusal('N16-wrong-scope','lookup','scope',lambda:codec.lookup(ref,store,scope='other-scope'))
            self.refusal('N17-missing-R','lookup','lookup-missing',lambda:codec.lookup(ref,self.store(),scope=self.scope))
            wrong=dict(ref,digest='0'*64)
            store.memory._receipts[wrong['digest']]=prepared.capsule
            self.refusal('N18-digest','lookup','lookup-mismatch',lambda:codec.lookup(wrong,store,scope=self.scope))
            del store.memory._wires[reference(self.wire)['digest']]
            self.refusal('N19-missing-W','lookup','lookup-missing',lambda:codec.lookup(ref,store,scope=self.scope))
            mutations=[('N03-extra','record',lambda r:r['observation'].update(extra=True)),
                ('N04-header','association',lambda r:r['observation']['expected_header'].update(configured_members=44)),
                ('N05-interface','association',lambda r:r['objects']['interface'][0]['future_capsule_control'].update(flag=1)),
                ('N06-order','association',lambda r:r['objects']['provider'].reverse()),
                ('N07-request','association',lambda r:r['observation']['request'].update(source='/other/request.vive')),
                ('N08-function','association',lambda r:r['observation']['function'].update(name='absent_worker')),
                ('N09-bool-offset','record',lambda r:r['observation']['body_offsets'].__setitem__(0,True))]
            for label,reason,change in mutations:
                self.refusal(label,'precondition',reason,lambda change=change:self.prepare(altered_evidence(self.row,self.wire,change)))
            for label,change in [('N10-policy',lambda w:w['result']['dependencies']['source_graph_limits'].update(modules=33)),
                                 ('N11-site',lambda w:w['result']['facts']['site'].update(head_span=[14,4,14,6]))]:
                w=json.loads(self.wire);change(w)
                self.refusal(label,'precondition','association',lambda w=w:self.prepare(replace(self.evidence,worker_stdout=canon(w)+b'\n')))
            self.refusal('N01-empty','precondition','scope',lambda:self.prepare(scope=''))
            self.refusal('N02-unicode','precondition','scope',lambda:self.prepare(scope='café'))
            for label,record_bytes,scope_error in [
                    ('noncanonical',json.dumps(self.row,ensure_ascii=False).encode()+b'\n',False),
                    ('wrong-kind',canon({**self.row,'schema':'custody-receipt/0'})+b'\n',False),
                    ('record-scope',canon({**self.row,'scope':'other-scope'})+b'\n',True)]:
                storage=self.store();storage.memory._wires[reference(self.wire)['digest']]=self.wire
                storage.memory._receipts[reference(record_bytes)['digest']]=record_bytes
                offered=dict(schema='custody-owned-capsule/0',scope=self.scope,**reference(record_bytes))
                self.refusal(label,'lookup','scope' if scope_error else 'record',lambda offered=offered:codec.lookup(offered,storage,scope=self.scope))
            row=deepcopy(self.row);row['objects']['interface'][0]['future_capsule_control']['flag']=1
            raw=canon(row)+b'\n';storage=self.store()
            storage.memory._wires[reference(self.wire)['digest']]=self.wire
            storage.memory._receipts[reference(raw)['digest']]=raw
            offered=dict(schema='custody-owned-capsule/0',scope=self.scope,**reference(raw))
            self.refusal('rehash-association','lookup','association',lambda:codec.lookup(offered,storage,scope=self.scope))

        def test_C08(self):
            prepared=self.prepare();_,store=self.publish(prepared)
            old=prepared.reference;historical=codec.lookup(old,store,scope=self.scope)
            value=historical.value;value['observation']['legacyreply']['body']='mutated decoded copy'
            row=deepcopy(self.row);row['observation']['legacyreply']['retained_new_observation']=True
            newer=self.prepare(make_evidence(row,self.wire));codec.publish(newer,store,scope=self.scope)
            self.assertNotEqual(newer.reference,old)
            self.assertEqual(codec.lookup(old,store,scope=self.scope).capsule,historical.capsule)
            reopened=Store(store.memory);reopened.durability_confirmed=False;reopened.durability_status='reopened-no-fsync-confirmation'
            self.assertEqual(codec.lookup(old,reopened,scope=self.scope).wire,self.wire)
            self.refusal('scope-storage-lost','lookup','lookup-missing',lambda:codec.lookup(old,self.store(),scope=self.scope))

        def test_C09(self):
            old_presenter=dict(schema='custody-focused/0',source_identity='manual-old')
            request=self.row['observation']['request'];reply=json.loads(self.wire)
            old=delivery.prepare(request,reply,self.wire,old_presenter)
            raw_store=delivery.MemoryStore();delivery.publish(old,raw_store)
            self.assertEqual(delivery.lookup(old.reference,raw_store),old.receipt)
            self.assertEqual(delivery.original(reference(self.wire),raw_store),self.wire)
            self.refusal('old-ref-new-endpoint','lookup','record',lambda:codec.lookup(old.reference,raw_store,scope=self.scope))
            new=self.prepare()
            raw_store._receipts[reference(new.capsule)['digest']]=new.capsule
            with self.assertRaises(delivery.DeliveryUnavailable):delivery.lookup(reference(new.capsule),raw_store)
            CHECKS.append(dict(id='C09-v0',outcome='old-byte-contract-unchanged'))

    return CapsuleCases


def post_review_cases(codec, delivery, fmt, fixtures):
    original = build_tests(codec, delivery, fmt, fixtures)

    class PostReviewDurabilityCases(original):
        def committed_bytes_remain(self, prepared, store):
            self.assertEqual(store.memory._receipts[prepared.reference['digest']], prepared.capsule)
            self.assertEqual(store.memory._wires[reference(prepared.wire)['digest']], prepared.wire)
            self.assertIn('commit', store.events)
            self.assertNotIn('focus-returned', store.events)

        def test_D01(self):
            """Actual exception object wins over a later failing readback path."""
            sync_cause = OSError('post-review selected sync cause')
            later_cause = OSError('post-review later committed read failure')

            class CauseBeforeRead(Store):
                def commit(self, transaction):
                    super().commit(transaction)
                    self.durability_confirmed = False
                    self.durability_status = 'published-durability-unconfirmed'
                    self.durability_error = sync_cause

                def read_receipt(self, digest):
                    self.events.append('later-failing-record-read')
                    raise later_cause

                def read_wire(self, digest):
                    self.events.append('later-failing-wire-read')
                    raise later_cause

            store = CauseBeforeRead(delivery.MemoryStore())
            prepared = self.prepare()
            error = self.refusal('post-review-D01', 'store', 'durability-unconfirmed',
                lambda:self.publish(prepared, store), sync_cause)
            self.assertIs(error.__cause__, sync_cause)
            self.assertIs(error.durability_error, sync_cause)
            self.assertEqual(error.durability_status, 'published-durability-unconfirmed')
            self.committed_bytes_remain(prepared, store)

        def test_D02(self):
            """A required sync getter fails only after successful commit."""
            cause = OSError('post-review required durability getter')
            inner = self.store()

            class RequiredGetter:
                committed = False

                def __getattr__(self, name):
                    return getattr(inner, name)

                def commit(self, transaction):
                    inner.commit(transaction)
                    self.committed = True

                @property
                def durability_confirmed(self):
                    if self.committed:
                        raise cause
                    return inner.durability_confirmed

            store = RequiredGetter()
            prepared = self.prepare()
            error = self.refusal('post-review-D02', 'store', 'durability-unconfirmed',
                lambda:self.publish(prepared, store), cause)
            self.assertIs(error.__cause__, cause)
            self.committed_bytes_remain(prepared, inner)

        def test_D03(self):
            """False sync status plus an error-detail getter failure stays uncertain."""
            cause = OSError('post-review durability error getter')
            inner = self.store('sync')

            class ErrorGetter:
                committed = False

                def __getattr__(self, name):
                    return getattr(inner, name)

                def commit(self, transaction):
                    inner.commit(transaction)
                    self.committed = True

                @property
                def durability_error(self):
                    if self.committed:
                        raise cause
                    return None

            store = ErrorGetter()
            prepared = self.prepare()
            error = self.refusal('post-review-D03', 'store', 'durability-unconfirmed',
                lambda:self.publish(prepared, store), cause)
            self.assertIs(error.__cause__, cause)
            self.assertEqual(error.durability_status, 'published-durability-unconfirmed')
            self.committed_bytes_remain(prepared, inner)

    return PostReviewDurabilityCases


def _known(path, identity, message):
    raw=path.read_bytes()
    if (len(raw),gid(raw))!=identity:raise ValueError(message)
    return raw


def _fixtures():
    raw=_known(DATA/'literals.json',DATA_INDEX,'independent literal index differs')
    index=json.loads(raw);fixtures=[]
    names=('M01-crlf-owner','M02-shadow','M03-active-empty-loop')
    if [row['id'] for row in index['cases']]!=list(names):raise ValueError('literal roster differs')
    for name,row in zip(names,index['cases']):
        if set(row['files'])!={'capsule','wire','focus'}:raise ValueError('literal kinds differ')
        values={}
        for kind in ('capsule','wire','focus'):
            member=row['files'][kind]
            relative='fixtures/'+name+'/'+kind+'.jsonl'
            if member['path']!=relative:raise ValueError('literal path differs')
            values[kind]=_known(DATA/relative,(member['bytes'],member['blob']),'frozen literal differs')
        fixtures.append((json.loads(values['capsule']),values['wire'],values['focus']))
    return fixtures


def _sources():
    return [(name,_known(ROOT/path,(size,identity),'known pure helper differs'),str(ROOT/path))
            for name,path,size,identity in HELPERS]


def load_tests(loader,tests,pattern):
    # Ordinary discovery uses maintained pure imports and installs no audit hook
    # or bytecode policy. Source pins belong to the explicit standalone run;
    # normal regression tests must exercise the currently edited implementation.
    fixtures=_fixtures()
    from surface.tools import custody_capsule, focused_delivery, custody_format
    return loader.loadTestsFromTestCase(post_review_cases(custody_capsule,focused_delivery,custody_format,fixtures))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate',type=Path,default=ROOT/'surface/tools/custody_capsule.py')
    args=parser.parse_args()
    if CODEC is None or HELPERS is None:raise ValueError('Root-reviewed codec/helper source slots unbound')
    raw=_known(args.candidate,CODEC,'selected codec source differs')
    fixtures=_fixtures()
    sources=_sources()
    sys.dont_write_bytecode=True
    if any(n=='surface' or n.startswith('surface.') for n in sys.modules):raise ValueError('unexpected repository namespace')
    for name in ('surface','surface.tools'):
        module=ModuleType(name);module.__path__=[];sys.modules[name]=module
    sys.modules['surface'].tools=sys.modules['surface.tools']
    sys.addaudithook(audit)
    for name,data,path in sources:
        module=ModuleType(name);module.__file__=path;module.__package__='surface.tools'
        sys.modules[name]=module;setattr(sys.modules['surface.tools'],name.rsplit('.',1)[1],module)
        exec(compile(data,path,'exec'),module.__dict__)
    module=ModuleType('surface.tools._capsule_candidate');module.__file__=str(args.candidate);module.__package__='surface.tools'
    sys.modules[module.__name__]=module;exec(compile(raw,str(args.candidate),'exec'),module.__dict__)
    delivery=sys.modules['surface.tools.focused_delivery'];fmt=sys.modules['surface.tools.custody_format']
    cls=post_review_cases(module,delivery,fmt,fixtures)
    with ExitStack() as stack:
        for name in ('Popen','run','check_output','call','check_call'):stack.enter_context(patch.object(subprocess,name,side_effect=blocked('process')))
        result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(cls))
    failures=result.failures+result.errors
    ok=result.wasSuccessful() and result.testsRun==12 and not result.skipped and not any(DENIED.values())
    print(json.dumps(dict(schema='independent-capsule-tests/1',passed=ok,tests=result.testsRun,
        independent_methods=9,post_review_methods=3,skipped=len(result.skipped),checks=CHECKS,guards=DENIED,first_failure=failures[0][1] if failures else None,
        candidate=dict(bytes=len(raw),blob=gid(raw)),real_store_or_source_executions=0,
        caveats=['C03 upstream failures reuse prior join controls; no fresh Source check here.',
                 'Exact16KiB focus boundary is generic framing only.', 'All durability/scope-reopen events use trusted simulated adapters; no actual disk-sync qualification.']),indent=2))
    return 0 if ok else 1


if __name__=='__main__':raise SystemExit(main())
