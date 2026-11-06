"""Independent literal transport/storage controls, not worker admission tests."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import unittest

from surface.tools import focused_delivery as d
from surface.tools import custody_format

ROOT=Path(__file__).resolve().parents[3]
FIXTURES=ROOT/'surface/tests/context/focused-delivery/fixtures'


def wire(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()+b'\n'


def reference(raw):
    return dict(algorithm='sha256',digest=hashlib.sha256(raw).hexdigest(),bytes=len(raw))


def reverse(value):
    if type(value) is dict:return {key:reverse(value[key]) for key in reversed(value)}
    if type(value) is list:return [reverse(v) for v in value]
    return value


class Objects:
    def __init__(self, receipt, original, receipt_key=None, wire_key=None):
        self.receipts={receipt_key or reference(receipt)['digest']:receipt}
        self.wires={wire_key or reference(original)['digest']:original}
    def read_receipt(self,key):return self.receipts[key]
    def read_wire(self,key):return self.wires[key]


class FaultStore:
    """Trusted storage-fault adapter; no client mutation hook."""
    def __init__(self,operation,nth):self.base=d.MemoryStore();self.operation=operation;self.nth=nth;self.calls=0;self.hit=False
    def begin(self):
        inner=self.base.begin();owner=self
        class Transaction:
            def __init__(self):self.inner=inner
            def call(self,kind,name,*args):
                if kind==owner.operation:
                    owner.calls+=1
                    if owner.calls==owner.nth:
                        owner.hit=True
                        if kind=='write':raise OSError('independent storage refusal')
                        return getattr(inner,name)(*args)+b'!'
                return getattr(inner,name)(*args)
            def write_wire(self,*args):return self.call('write','write_wire',*args)
            def write_receipt(self,*args):return self.call('write','write_receipt',*args)
            def read_wire(self,*args):return self.call('read','read_wire',*args)
            def read_receipt(self,*args):return self.call('read','read_receipt',*args)
        return Transaction()
    def commit(self,transaction):return self.base.commit(transaction.inner)
    def read_wire(self,key):return self.base.read_wire(key)
    def read_receipt(self,key):return self.base.read_receipt(key)


class FocusedDelivery(unittest.TestCase):
    def fixture(self,name='A01'):
        base=FIXTURES/name;w=(base/'wire.jsonl').read_bytes();r=(base/'receipt.jsonl').read_bytes();f=(base/'focus.jsonl').read_bytes();body=json.loads(r)
        return w,r,f,body
    def prepare(self,name='A01'):
        w,r,f,b=self.fixture(name)
        return d.prepare(deepcopy(b['request']),deepcopy(b['reply']),w,deepcopy(b['presenter']))
    def test_four_independent_literal_triples_and_exact_lookup(self):
        for name in ['A04','A09','A11','A01']:
            with self.subTest(name=name):
                w,r,f,b=self.fixture(name);p=self.prepare(name);store=d.MemoryStore()
                self.assertEqual((p.wire,p.receipt,p.focus),(w,r,f));self.assertEqual(p.reference,reference(r))
                self.assertEqual(d.publish(p,store),f);self.assertEqual(d.lookup(reference(r),store),r)
                self.assertEqual(d.original(b['original_wire'],store),w);self.assertEqual(d.expanded(w),w)
                observed=json.loads(f)['facts'];self.assertEqual(wire(custody_format.decode(observed)),wire(b['reply']['result']['facts']))
    def test_input_order_is_not_a_new_identity_with_fixed_original_wire(self):
        w,r,f,b=self.fixture('A04');p=d.prepare(reverse(b['request']),reverse(b['reply']),w,reverse(b['presenter']))
        self.assertEqual((p.receipt,p.focus),(r,f))
    def test_noncanonical_original_wire_is_preserved_and_separately_identified(self):
        w,r,f,b=self.fixture('A04');other=json.dumps(reverse(b['reply']),ensure_ascii=False).encode()+b'\n';self.assertNotEqual(other,w)
        p=d.prepare(b['request'],b['reply'],other,b['presenter']);store=d.MemoryStore();d.publish(p,store)
        self.assertEqual(d.expanded(other),other);self.assertEqual(d.original(reference(other),store),other)
        self.assertNotEqual(p.reference,reference(r));self.assertEqual(json.loads(p.receipt)['original_wire'],reference(other))
    def test_prepared_and_lookup_values_do_not_alias_mutable_callers(self):
        w,r,f,b=self.fixture('A11');request=deepcopy(b['request']);reply=deepcopy(b['reply']);presenter=deepcopy(b['presenter'])
        p=d.prepare(request,reply,w,presenter);request['source']='changed';reply['result']['facts']['live'].clear();presenter['source_identity']='changed'
        self.assertEqual((p.receipt,p.focus),(r,f));ref=p.reference;ref['bytes']=False;self.assertEqual(p.reference,reference(r))
        store=d.MemoryStore();d.publish(p,store);decoded=json.loads(d.lookup(reference(r),store));decoded['reply'].clear();self.assertEqual(d.lookup(reference(r),store),r)
    def test_reply_wire_mismatch_never_normalizes_bool_or_unknown_fields(self):
        w,r,f,b=self.fixture()
        for alter in [lambda x:x.pop('unknown_outer'),lambda x:x['unknown_outer']['must_survive'].__setitem__(0,1),lambda x:x['result']['dependencies']['unknown']['ordered'].reverse()]:
            changed=deepcopy(b['reply']);alter(changed)
            with self.subTest(changed=changed),self.assertRaises(d.DeliveryUnavailable) as result:d.prepare(b['request'],changed,w,b['presenter'])
            self.assertEqual(result.exception.reason,'reply-mismatch')
    def test_failed_staging_and_both_readbacks_publish_no_object(self):
        p=self.prepare()
        for operation in ['write','read']:
            for nth in [1,2]:
                with self.subTest(operation=operation,nth=nth):
                    store=FaultStore(operation,nth)
                    with self.assertRaises(d.DeliveryUnavailable) as result:d.publish(p,store)
                    self.assertEqual(result.exception.reason,'store-write' if operation=='write' else 'store-readback')
                    self.assertTrue(store.hit)
                    with self.assertRaises(d.DeliveryUnavailable):d.lookup(p.reference,store)
    def test_missing_and_changed_companion_refuse_without_fallback(self):
        w,r,f,b=self.fixture();store=Objects(r,w);store.wires.clear()
        with self.assertRaises(d.DeliveryUnavailable):d.lookup(reference(r),store)
        store=Objects(r,w+b' ' ,wire_key=reference(w)['digest'])
        with self.assertRaises(d.DeliveryUnavailable):d.lookup(reference(r),store)
    def test_physical_receipt_rewrites_and_rekeying_still_refuse(self):
        w,r,f,b=self.fixture()
        alternatives=[json.dumps(reverse(b),ensure_ascii=False).encode()+b'\n',r[:-1],r+b'\n',r[:-1]+b'\r\n']
        for changed in alternatives:
            for rekey in [False,True]:
                with self.subTest(rekey=rekey,tail=changed[-5:]):
                    key=reference(changed) if rekey else reference(r);store=Objects(changed,w,receipt_key=key['digest'])
                    with self.assertRaises(d.DeliveryUnavailable):d.lookup(key,store)
    def test_reference_types_counts_and_extra_fields_are_strict(self):
        w,r,f,b=self.fixture();store=Objects(r,w);ref=reference(r)
        variants=[dict(ref,bytes=True),dict(ref,bytes=-1),dict(ref,digest=ref['digest'].upper()),dict(ref,algorithm='sha1'),dict(ref,extra=1),dict(ref,digest=None),{k:v for k,v in ref.items() if k!='bytes'}]
        for bad in variants:
            with self.subTest(reference=bad),self.assertRaises(d.DeliveryUnavailable):d.lookup(bad,store)
    def test_strict_wire_json_and_physical_frame_failures(self):
        for raw in [b'{}',b'{}\n\n',b'\xef\xbb\xbf{}\n',b'{"x":1,"x":2}\n',b'{"x":1.5}\n',b'{"x":NaN}\n',b'{"x":"\\ud800"}\n',b'\xff\n']:
            with self.subTest(raw=raw),self.assertRaises(d.DeliveryUnavailable):d.expanded(raw)
    def test_failure_frame_has_no_facts_or_receipt(self):
        value=dict(schema='custody-delivery-failure/0',status='unavailable',phase='store',reason='store-write',core_admission='not-run',public_basis=False)
        self.assertEqual(d.failure('store','store-write'),wire(value))
    def test_semantic_corruptions_stay_bound_to_independent_manual_oracle(self):
        for name,alter in [('A04',lambda x:x['v'].__setitem__('live',[1])),('A09',lambda x:x['v'].__setitem__('loop',None)),('A11',lambda x:x['v'].__setitem__('trap_duty',[[0,'close_reader','owning-caller']]))]:
            w,r,f,b=self.fixture(name);facts=json.loads(f)['facts'];alter(facts)
            self.assertNotEqual(wire(custody_format.decode(facts)),wire(b['reply']['result']['facts']))
    def test_eighteen_independent_byte_boundary_recipes(self):
        manifest=json.loads((FIXTURES/'manifest.json').read_text())
        for row in manifest['boundaries']:
            with self.subTest(boundary=row['id']):
                kind=row['kind'];filename='wire' if kind=='worker_wire' else kind;value=json.loads((FIXTURES/'A01'/(filename+'.jsonl')).read_bytes());parent=value
                for key in row['padding_path'][:-1]:parent=parent[key]
                key=row['padding_path'][-1];initial=parent[key] if row['initial_padding'] is None else row['initial_padding'];padding='x'*row['append_ascii_count'];replace=row['replacement']
                if replace:padding=padding.replace(replace['old'],replace['new'],replace['occurrences'])
                parent[key]=initial+padding;raw=wire(value);self.assertEqual((len(raw),hashlib.sha256(raw).hexdigest()),(row['bytes'],row['sha256']))
                limit=32768 if kind=='receipt' else 16384;phase='precondition' if kind=='worker_wire' else 'format';reason={'worker_wire':'wire-budget','receipt':'receipt-budget','focus':'focus-budget'}[kind]
                if len(raw)>limit:
                    with self.assertRaises(d.DeliveryUnavailable) as result:d.frame(value,limit,phase,reason)
                    self.assertEqual(result.exception.reason,reason)
                else:self.assertEqual(d.frame(value,limit,phase,reason),raw)
    def test_forged_prepared_focus_is_refused_before_publication(self):
        w,r,f,b=self.fixture();value=json.loads(f);value['public_basis']=True
        forged=d.Prepared(focus=wire(value),receipt=r,wire=w);store=d.MemoryStore()
        with self.assertRaises(d.DeliveryUnavailable):d.publish(forged,store)
        with self.assertRaises(d.DeliveryUnavailable):d.lookup(reference(r),store)
    def test_committed_limits_are_idempotent_without_eviction(self):
        w,r,f,b=self.fixture();p=self.prepare();store=d.MemoryStore(max_objects=2,max_bytes=len(w)+len(r))
        self.assertEqual(d.publish(p,store),f);self.assertEqual(d.publish(p,store),f)
        with self.assertRaises(d.DeliveryUnavailable):d.publish(self.prepare('A04'),store)
        self.assertEqual(d.lookup(reference(r),store),r)
        empty=d.MemoryStore(max_objects=2,max_bytes=1)
        with self.assertRaises(d.DeliveryUnavailable):d.publish(p,empty)
        with self.assertRaises(d.DeliveryUnavailable):d.lookup(reference(r),empty)
    def test_unknown_facts_fields_use_complete_expanded_fallback(self):
        w,r,f,b=self.fixture();reply=deepcopy(b['reply']);reply['result']['facts']['future']={'preserve':[True,1,'é']};w=wire(reply)
        p=d.prepare(b['request'],reply,w,b['presenter']);encoded=json.loads(p.focus)['facts']
        self.assertEqual(encoded['format'],'custody-facts-expanded/0');self.assertEqual(wire(custody_format.decode(encoded)),wire(reply['result']['facts']))


if __name__=='__main__':unittest.main()
