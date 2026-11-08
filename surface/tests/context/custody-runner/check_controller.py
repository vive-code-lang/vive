# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Six independent fake control groups. Root must bind repaired source first."""
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import stat
import subprocess
import sys
from types import ModuleType, SimpleNamespace as NS
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
# Root selects the reviewed source, never a command-line offered hash.
CONTROLLER_SOURCE = {'path':str(Path(__file__).resolve().with_name('check_live.py')),'bytes':24310,'blob':'e2ac74a4ae989b399dcdd07ca96c8bbcc4a8eb8e'}
WIRE = b'{"result":{"dependencies":{"query":{"checked_queries":2}}}}\n'
REVISION = '1'*40
COUNTERS = dict(process=0, signal=0, network=0, Source=0, writes=0)


def require(value, reason):
    if not value:raise AssertionError(reason)


def audit(event,args):
    kind=None
    if event in ('subprocess.Popen','os.system','os.posix_spawn','os.fork'):kind='process'
    elif event in ('os.kill','os.killpg'):kind='signal'
    elif event.startswith('socket.'):kind='network'
    elif event=='import' and (args[0]=='surface' or args[0].startswith('surface.')):kind='Source'
    elif event in ('os.mkdir','os.chmod','os.remove','os.rename','os.rmdir'):kind='writes'
    elif event=='open' and ((isinstance(args[1],str) and any(c in args[1] for c in 'wax+'))
                            or isinstance(args[2],int) and args[2]&0o1103):kind='writes'
    if kind:
        COUNTERS[kind]+=1;raise AssertionError('forbidden actual effect: '+event)


def load_selected():
    row=CONTROLLER_SOURCE
    require(type(row) is dict and set(row)=={'path','bytes','blob'},'Root source selection pending')
    raw=Path(row['path']).read_bytes()
    require(type(row['bytes']) is int and len(raw)==row['bytes'] and
        hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['blob'],'known controller source differs')
    module=ModuleType('_fake_custody_live_controller');module.__file__=row['path']
    exec(compile(raw,row['path'],'exec',dont_inherit=True),module.__dict__)
    return module


class Harness:
    """Fixed two-actor fake observations, not an input/runtime preflight model."""
    def __init__(self):
        self.m=load_selected();self.cls=self.m.Controller
        self.events=[];self.saved=[];self.raw={};self.calls=[]
        self.fault=None;self.guard_fault=None;self.raw_failure=False;self.existing=False
        self.sentinel=dict(raw=b'original report',mode=0o640,identity=(1,2,15,3,4,stat.S_IFREG|0o640))
        self.original_sentinel=deepcopy(self.sentinel)
        self.m.sys=NS(argv=['fake-controller'],platform='linux',stderr=io.StringIO(),stdout=io.StringIO())
        self.m.os=NS(getcwd=lambda:'/selected/cwd')
        self.m.signal=NS(SIGCHLD=17,SIG_DFL=0,signal=lambda *a:self.events.append('fake-signal-reset'))
        self.c=self.cls(REVISION,self.m.OUTPUT)
        require(not self.events,'constructor created output')
        self.c.bind=self.bind;self.c.load_runner=self.load_runner
        self.c.guard=self.guard;self.c.save=self.save;self.c.own=self.own
        self.m.case_state=lambda:{'fake':'unchanged'}

    def bind(self):
        self.events.append('bind');c=self.c;c.bound=True;c.python='/selected/python'
        request=dict(schema='internal-captured-bridge-request/1',source='/selected/client.vive',
            provider='/selected/provider.vive',artifact='/selected/query.elf',build_record='/selected/build.json',
            selection=dict(function=1,function_span=[1,1,1,2],statement=2,head_span=[2,1,2,2]))
        c.rows=[dict(id='P01/m'+str(mode),mode=mode,request=deepcopy(request)) for mode in (0,1)]
        c.expected=(WIRE,WIRE)
        c.specs=[dict(index=mode,id=row['id'],mode=mode,request=deepcopy(request),
            original_request_path='/selected/m'+str(mode)+'.json',cwd=str(self.m.ROOT),
            environment=deepcopy(self.m.ENV),timeout=600) for mode,row in enumerate(c.rows)]
        self.guard('initial')

    def load_runner(self):
        c=self.c;self.events.append('load-runner')
        for spec in c.specs:
            spec['argv']=[c.python,'-I','-S','-B',*(['-O'] if spec['mode'] else []),'-c','fixed synthetic launcher']
        c.spec_bytes=self.m.canonical(c.specs);c.report['planned']=deepcopy(c.specs)
        c.runner=NS(prepare_request=self.prepare,run_worker=self.worker)

    def prepare(self,directory,request):
        self.events.append('prepare')
        raw=self.m.canonical(request)
        if self.fault=='request':raw+=b' '
        return NS(request_bytes=raw,stdin=b'owned synthetic stdin',inputs=())

    def worker(self,prepared,**kwargs):
        index=len(self.calls);self.calls.append(dict(stdin=prepared.stdin,**kwargs))
        argv=deepcopy(self.c.specs[index]['argv'])
        if self.fault in ('timeout','interrupt'):
            error=subprocess.TimeoutExpired(argv,600) if self.fault=='timeout' else KeyboardInterrupt('original interrupt')
            error.stdout=b'partial stdout\x00';error.stderr=b'partial stderr\xff';error.cmd=argv
            self.original_error=error;raise error
        result=NS(args=argv,returncode=0,stdout=WIRE,stderr=b'')
        if self.fault=='wire':result.stdout=WIRE+b' '
        if self.fault=='returncode':result.returncode=2
        if self.fault=='argv':result.args.append('--unselected')
        return result

    def guard(self,label):
        self.events.append('guard:'+label)
        if label==self.guard_fault:raise ValueError('late '+label+' guard')
        self.c.report['guards'].append(label)

    def save(self):
        require(self.c.output_owned,'fake save attempted unknown output')
        self.events.append('save');self.saved.append(deepcopy(self.c.report))

    def own(self,name,raw):
        require(type(raw) is bytes,'fake recorder expects bytes')
        if self.raw_failure and name.endswith('stdout.bin'):raise OSError('receipt IO after timeout')
        require(name not in self.raw,'fake output collision');self.raw[name]=raw
        return dict(path=name,bytes=len(raw),blob='synthetic-'+name,identity=[1,len(self.raw),len(raw),3,4,stat.S_IFREG|0o600])

    def main(self):
        parser=NS(add_argument=lambda *a,**k:None,
            parse_args=lambda:NS(source_revision=REVISION,artifacts=self.m.OUTPUT))
        info=NS(st_dev=1,st_ino=2,st_mode=stat.S_IFDIR|0o700)
        def mkdir(path,*a,**k):self.events.append('fake-mkdir')
        with patch.object(self.m,'Controller',lambda *a:self.c), \
             patch.object(self.m.argparse,'ArgumentParser',lambda **k:parser), \
             patch.object(Path,'cwd',return_value=self.m.ROOT), \
             patch.object(Path,'exists',return_value=self.existing), \
             patch.object(Path,'is_symlink',return_value=False), \
             patch.object(Path,'mkdir',mkdir),patch.object(Path,'lstat',return_value=info), \
             patch.object(sys,'stderr',io.StringIO()):
            return self.m.main()


class ControllerControls(unittest.TestCase):
    def test_L01_success_records_and_protected_copy_boundaries(self):
        h=Harness();self.assertEqual(h.main(),0);r=h.c.report
        self.assertEqual((r['workers_completed'],r['workers_validated'],r['worker_reported_queries']),(2,2,4))
        self.assertEqual(r['guards'],['initial','before:P01/m0','after:P01/m0','before:P01/m1','after:P01/m1','final','finally'])
        self.assertEqual(r['child_attempts_predicted'],4);self.assertIsNone(r['independent_inner_process_count'])
        self.assertEqual(len(h.calls),2);self.assertEqual(r['runner_calls'],2)
        r['actors'][0]['argv'].append('actor-only')
        self.assertNotIn('actor-only',h.c.specs[0]['argv']);self.assertNotIn('actor-only',h.saved[-1]['actors'][0]['argv'])
        fact=dict(bytes=3,blob='literal',identity=[1,2,3,4,5,stat.S_IFREG|0o600]);path=Path('/synthetic/input')
        with patch.object(h.m,'read_file',return_value=(fact,b'abc')):
            self.assertEqual(h.c.protect(path,retain=True),b'abc')
        h.c.report['inputs'][str(path)]['identity'][0]=99
        self.assertEqual(h.c.protected[str(path)]['identity'][0],1)
        self.assertEqual(fact['identity'][0],1)

    def test_L02_first_fault_stops_second_runner_and_preserves_raw(self):
        for fault in ('wire','returncode','argv','timeout','request'):
            with self.subTest(fault=fault):
                h=Harness();h.fault=fault;self.assertEqual(h.main(),1)
                self.assertEqual(len(h.calls),0 if fault=='request' else 1)
                self.assertIsNotNone(h.c.report['first_failure']);self.assertNotIn('passed',h.c.report['status'])
                self.assertEqual(h.c.report['workers_validated'],0)
                if fault!='request':
                    self.assertIn('00-stdin.bin',h.raw);self.assertIn('00-stdout.bin',h.raw);self.assertIn('00-stderr.bin',h.raw)
                if fault=='timeout':
                    self.assertEqual(h.raw['00-stdout.bin'],b'partial stdout\x00')
                    self.assertEqual(h.raw['00-stderr.bin'],b'partial stderr\xff')
                    self.assertEqual(h.c.report['first_failure']['type'],'TimeoutExpired')

    def test_L03_interrupt_records_first_cause_and_partial_streams(self):
        h=Harness();h.fault='interrupt';self.assertEqual(h.main(),1)
        self.assertEqual(len(h.calls),1);self.assertEqual(h.c.report['first_failure']['type'],'KeyboardInterrupt')
        self.assertEqual(h.raw['00-stdout.bin'],b'partial stdout\x00');self.assertEqual(h.raw['00-stderr.bin'],b'partial stderr\xff')
        first=deepcopy(h.c.report['first_failure']);h.c.report['failures'][0]['reason']='mutated report row'
        h.c.failure(ValueError('secondary failure'));self.assertEqual(h.c.report['first_failure'],first)

    def test_L04_timeout_precedes_failed_raw_receipt(self):
        h=Harness();h.fault='timeout';h.raw_failure=True;self.assertEqual(h.main(),1)
        self.assertEqual(h.c.report['first_failure']['type'],'TimeoutExpired')
        self.assertEqual(h.c.report['first_failure']['reason'],str(h.original_error));self.assertEqual(len(h.calls),1)
        self.assertEqual(h.original_error.stdout,b'partial stdout\x00');self.assertEqual(h.original_error.stderr,b'partial stderr\xff')
        self.assertTrue(any(r['type']=='OSError' for r in h.c.report['failures']))

    def test_L05_late_guards_cannot_produce_success_status(self):
        for label in ('final','finally'):
            with self.subTest(label=label):
                h=Harness();h.guard_fault=label;self.assertEqual(h.main(),1)
                self.assertEqual(h.c.report['workers_validated'],2)
                self.assertEqual(h.c.report['first_failure']['reason'],'late '+label+' guard')
                self.assertEqual(h.c.report['status'],'failed-two-stdin-workers')

    def test_L06_constructor_and_existing_output_are_write_free(self):
        h=Harness();self.assertFalse(h.events);self.assertFalse(h.c.output_owned)
        h.existing=True;self.assertEqual(h.main(),1)
        self.assertFalse(h.c.output_owned);self.assertEqual(h.sentinel,h.original_sentinel)
        self.assertFalse(any(e=='save' or e=='fake-mkdir' or e.startswith('guard:') for e in h.events))
        fresh=Harness();self.assertEqual(fresh.main(),0)
        self.assertLess(fresh.events.index('save'),fresh.events.index('bind'))
        self.assertLess(fresh.events.index('save'),fresh.events.index('prepare'))


if __name__=='__main__':
    sys.addaudithook(audit)
    program = unittest.main(exit=False)
    require(program.result.wasSuccessful(), 'controller control failures')
    require(program.result.testsRun == 6, 'incomplete controller controls')
    require(not any(COUNTERS.values()), 'guarded effect attempted')
    print(json.dumps(dict(status='passed-six-controller-controls', methods=6,
        guarded_effects=COUNTERS, actual_workers_queries=0)))
