#!/usr/bin/env python3
"""Read-only restored-data inspection; no compiler/provider/target imports.

Two exact statements of the frozen runtime-admission reader are projected into
saved-data checks. Original bytes/answers remain unchanged; restored files gain
no execution authority. Full58 semantic producer/tool trust remains explicit.
"""
import argparse
import ast
from copy import deepcopy
import hashlib
import json
from pathlib import Path as PhysicalPath, PurePosixPath
import stat
import subprocess
import sys
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode=True
ROOT=next(p for p in PhysicalPath(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
ORIGIN=PhysicalPath('/home/shahzad/~~/vive')
HERE='surface/tests/pattern-scope-composition/'
DATA=ROOT/'docs/research/results/surface-pattern-scope'
C='28c6c4f1394a7176e288dd015c5ac591af87f71c'
D='ce8f679340fcfc4578ff39afe102248c9376bd9c'
AUDIT='e2ad2989f829a49718b87ee622823510de941477'
A='5266bb8dd8a96a1c3121dc137229376d2226d1d1'
B='d5801e3a7feaca95b6f39e216d476ce6f16170ea'
HASHES={'pattern-scope-optimized-products-01':'45e67ad99d797d3f42127629740df19101f6b545',
    'pattern-scope-normal-tools-normal-01':'30565759b7dcefa6f85a2a4d804b227f0ddc44e8',
    'pattern-scope-normal-tools-optimized-01':'5ee3ea4d3c80a5fa575fbac909cc2423eaa435c1',
    'pattern-scope-followthrough-01':'f6007467404037cefbf9c9f194794b6891a46ae3'}
MAP={str(ORIGIN/'.local/object-model-research'/name):DATA/'followups'/name for name in HASHES}
MAP.update({str(ORIGIN/'.local/object-model-research'/('pattern-scope-replay-'+name)):DATA/'runtime'/name for name in ('normal-01','normal-02')})


def need(v,m):
    if not v:raise ValueError(m)
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def frozen(pin,path):
    p=subprocess.run(['git','show',pin+':'+path],cwd=ROOT,capture_output=True,timeout=60)
    need(p.returncode==0 and not p.stderr,'immutable Git read failed');return p.stdout.decode()


class LogicalPath:
    """String/joins retain original paths; ALL filesystem operations are mapped."""
    def __init__(self,p):self.p=PhysicalPath(str(p))
    def __str__(self):return str(self.p)
    def __fspath__(self):return str(self.p)
    def __hash__(self):return hash(self.p)
    def __eq__(self,p):return str(self)==str(p)
    def __truediv__(self,p):return LogicalPath(self.p/str(p))
    @property
    def parent(self):return LogicalPath(self.p.parent)
    @property
    def parts(self):return self.p.parts
    def is_absolute(self):return self.p.is_absolute()
    def is_relative_to(self,p):return self.p.is_relative_to(PhysicalPath(str(p)))
    def relative_to(self,p):return self.p.relative_to(PhysicalPath(str(p)))
    def physical(self):
        for original,actual in sorted(MAP.items(),key=lambda x:-len(x[0])):
            if self.p.is_relative_to(original):
                result=actual/self.p.relative_to(original)
                need(result.resolve()==result,'symlink in restored mapped path');return result
        raise ValueError('No filesystem fallback for logical path: '+str(self))
    def resolve(self):self.physical();return self
    def lstat(self):return self.physical().lstat()
    def stat(self):return self.physical().stat()
    def is_dir(self):return self.physical().is_dir()
    def is_file(self):return self.physical().is_file()
    def read_bytes(self):return self.physical().read_bytes()
    def read_text(self):return self.physical().read_text()


def saved_workspace(tools):
    need(tools.root.physical()==MAP[str(tools.original)],'wrong explicitly restored tools tree')
    need(tools.root.physical()!=PhysicalPath(str(tools.original)),'inspector must not admit original live workspace')


def final_stat(tools,p):
    key=p.relative_to(tools.original/'work').as_posix()
    need(key in ('compiled/main/source.vive','compiled/main/provider.vive'),'unexpected handoff path')
    record=tools.r['checks'][-1]['after'][key]
    need(record['path']==str(p),'recorded final stat association path')
    raw=p.read_bytes();need([len(raw),blob(raw)]==[record['bytes'],record['blob']],'restored handoff content association')
    need(stat.S_IMODE(p.stat().st_mode)==stat.S_IMODE(record['identity'][5]),'restored handoff mode association')
    return record['identity']  # Historical association only; never a new live inode assertion.


def prepare():
    # Frozen auditor imports only stdlib; no producer/compiler/provider is run.
    module=ModuleType('_restored_e2ad');module.__file__=str(ROOT/HERE/'audit.py')
    sys.modules[module.__name__]=module
    exec(compile(frozen(AUDIT,HERE+'audit.py'),module.__file__,'exec'),module.__dict__)
    original=frozen(D,HERE+'followthrough.py');projected=original
    replacements=[
      ("    need(tools.root==tools.original,'runtime requires actual original edited pair, not an unqualified restored copy')",
       '    saved_workspace(tools)'),
      ("        same(replay_identity(p),info['identity'],'actual compiled handoff stat8');need(stat.S_IMODE(p.stat().st_mode)==0o640,'compiled pair0640')",
       "        same(final_stat(tools,p),info['identity'],'recorded final handoff stat8 association');need(stat.S_IMODE(p.stat().st_mode)==0o640,'compiled pair0640')")]
    for before,after in replacements:
        need(projected.count(before)==1,'source projection anchor not unique');projected=projected.replace(before,after,1)
    names=['need','same','blob','actor_plan','Receipt','prerequisites','replay_identity']
    nodes=[]
    for name in names:
        found=[n for n in ast.parse(projected).body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name==name]
        need(len(found)==1,'frozen selected-definition shape');nodes+=found
    namespace=dict(ROOT=LogicalPath(ORIGIN),HERE=HERE,Path=LogicalPath,PurePosixPath=PurePosixPath,
        deepcopy=deepcopy,hashlib=hashlib,json=json,stat=stat,NORMAL_BLOB='c047b83c5a2e30367f3e35af22e21f30da173c2f',
        saved_workspace=saved_workspace,final_stat=final_stat)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'git:'+D+':saved-prerequisite-projection','exec'),namespace)
    class Auditor:
        @staticmethod
        def Audit(root,origin):return module.Audit(root.physical(),PhysicalPath(str(origin)))
        @staticmethod
        def first_attempt(root,origin):return module.first_attempt(root.physical(),PhysicalPath(str(origin)))
    return module,namespace,Auditor,dict(source_git=D,path=HERE+'followthrough.py',original_blob=blob(original.encode()),
        projected_blob=blob(projected.encode()),replacements=[dict(before=x,after=y) for x,y in replacements],
        definitions=names,meaning='Saved-only projection; no new live workspace or runtime authorization')


def inspect_prerequisites(audit,ns,facade):
    build=json.loads(frozen(A,HERE+'refresh-build-approval.json'))['build']
    review=json.loads(frozen(B,HERE+'core-intake-refresh.json'))
    need(review['actual_build_approval_git']==A,'fixed A/B association')
    expected={PhysicalPath(x['path']):x for x in build['tool_artifacts']}
    bindings=[];kept=[]
    def bind(pin,path):
        text=frozen(pin,path);bindings.append(dict(git=pin,path=path,blob=blob(text.encode())));return text
    def keep(path,text,role):kept.append(dict(logical=str(path),blob=blob(text.encode()),role=role))
    def git_text(*args):
        need(len(args)==2 and args[0]=='show','only frozen source reads in saved adapter')
        pin,path=args[1].split(':',1);return frozen(pin,path)
    codec= audit.helpers()[1]  # Pure project_imports, not a compiler/checker.
    c=SimpleNamespace(rt=SimpleNamespace(decode=audit.decode,project_imports=codec.project_imports),
        reader=LogicalPath(ORIGIN/'.local/object-model-research/pattern-scope-followthrough-01/provider-tree'/HERE/'providers/reader.vive'),
        actual_elfs=expected,keep=keep,
        r=SimpleNamespace(identities={},bind=bind,git=git_text,out=LogicalPath('/saved-only/no-output'),
                          data={},h={'focus':SimpleNamespace(blob=blob)}))
    results=[]
    for name in ('pattern-scope-normal-tools-normal-01','pattern-scope-normal-tools-optimized-01'):
        # Hashes are fixed independently from the offered status/count fields.
        for selected in ('pattern-scope-optimized-products-01',name):
            need(blob((DATA/'followups'/selected/'report.json').read_bytes())==HASHES[selected],'fixed C report bytes')
        args=SimpleNamespace(normal_root=LogicalPath(ORIGIN/'.local/object-model-research/pattern-scope-replay-normal-02'),
            first_attempt=LogicalPath(ORIGIN/'.local/object-model-research/pattern-scope-replay-normal-01'),
            optimized_root=LogicalPath(ORIGIN/'.local/object-model-research/pattern-scope-optimized-products-01'),
            tools_root=LogicalPath(ORIGIN/'.local/object-model-research'/name),optimized_producer=C,tools_producer=C,
            optimized_report_blob=HASHES['pattern-scope-optimized-products-01'],tools_report_blob=HASHES[name])
        normal,handoff=ns['prerequisites'](c,args,facade)
        results.append(dict(tools=name,optimized_commands=157,tool_commands=58,handoff_engine=handoff['engine'],
            context=c.r.data['runtime_prerequisites']['scope'],runtime_authority=False))
    return dict(runs=results,source_bindings=bindings,virtual_receipt_retention=kept,
                mapped_file_identities_checked=len(c.r.identities),installed_tool_metadata='Fixed A objects; historical incremental reuse, no ELF reads/execution')


def inspect70(audit,ns):
    name='pattern-scope-followthrough-01';root=DATA/'followups'/name;raw=(root/'report.json').read_bytes()
    need(blob(raw)==HASHES[name],'fixed D report blob');r=audit.decode(raw)
    audit.same([r[k] for k in ('source_revision','status','first_failure','failures','remaining_outputs','completed_actors','validated_actors')],
        [D,'passed-finite-pattern-scope-followthrough',None,[],[],70,70],'D completion')
    plan=ns['actor_plan']();audit.same([x['label'] for x in r['commands']],plan,'frozen70 actor order')
    commands={x['label']:x for x in r['commands']};streams=0
    def data(info):
        label=info['path'];need(type(label) is str and label.startswith('$RUN_ROOT/'),'saved stream outside run')
        relative=label[len('$RUN_ROOT/'):]
        need(relative and not relative.startswith('/') and '..' not in PurePosixPath(relative).parts and
             PurePosixPath(relative).as_posix()==relative,'unsafe saved stream member')
        p=root/relative;need(p.resolve()==p and p.is_file(),'missing/redirected saved stream')
        b=p.read_bytes();audit.same([len(b),blob(b)],[info['bytes'],info['blob']],'70 raw bytes/blob');return b
    for row in r['commands']:
        need(row['outcome']=='completed' and row['validated'] is True and row['returncode']==0,'70 command incomplete')
        for key in ('stdout','stderr'):data(row[key]);streams+=1
    original=ORIGIN/r['artifacts_relative'];normalizer=lambda t:t.replace(str(original),'$RUN_ROOT').replace(str(ORIGIN),'$VIVE_ROOT')
    files=set()
    for info in r['files']:
        relative=info['path'].removeprefix('$RUN_ROOT/');need(relative!=info['path'] and '..' not in PurePosixPath(relative).parts,'70 file path')
        p=root/relative;need(p.resolve()==p and p.is_file(),'70 retained member missing')
        audit.same(normalizer(p.read_text()),info['text'],'70 retained original bytes');audit.same(format(stat.S_IMODE(p.stat().st_mode),'04o'),info['mode'],'70 retained modes');files.add(relative)
    need(len(files)==74,'70 retained inventory')
    expected_files=files|{'report.json'}|{x[key]['path'].removeprefix('$RUN_ROOT/') for x in r['commands'] for key in ('stdout','stderr')}
    actual_files=set()
    for p in root.rglob('*'):
        need(not p.is_symlink(),'70 restored symlink')
        if p.is_file():
            need(not p.read_bytes().startswith(b'\x7fELF'),'ELF payload in restored70')
            actual_files.add(p.relative_to(root).as_posix())
    audit.same(actual_files,expected_files,'complete215 restored70 member set')
    review=json.loads(frozen(B,HERE+'core-intake-refresh.json'))
    expected_review=audit.decode(json.dumps(review).replace(str(ORIGIN),'$VIVE_ROOT'))
    audit.same(r['Core_source_correspondence'],expected_review,'fixed B/current70 metadata')
    module=json.loads(frozen('5c6b893e8217dda47f6801d27087bd383c5ee65f',HERE+'module-values/cases.json'))
    edited=json.loads(frozen('e149619ea37cfc6aa6833f9e36c02904714ff57c',HERE+'normal-tools/cases.json'))
    codec=audit.helpers()[0];expected=[];retired=[]
    for cohort,packet in [('module',module),('edited',edited)]:
        literals=[]
        for h in packet['cases'] if cohort=='module' else packet['behavior_literals']:
            literals.append(dict(id=h['id'],inputs=h['inputs'],provider_kind='reader',provider={**packet['provider']['controls'],**h['control_changes']},
                result=h['result'] if cohort=='module' else h['after'],events=h['events'],custody=dict(zip(packet['custody_order'],h['custody']))))
        for style in ('inline','shared'):
            unit=cohort+'-'+style
            for i,row in enumerate(literals,1):
                actual=[audit.decode(line) for line in data(commands[unit+'-Reference-'+str(i)]['stdout']).decode().splitlines()]
                audit.same(actual,[codec.reference_literal(row,'result')],'independent frozen70 Reference value/error-zero/Fault')
                expected.append(dict(backend='Reference',unit=unit,history=row['id'],actual=actual))
            for mode in ('O0','O2') if cohort=='module' else ('O2',):
                for i,row in enumerate(literals,1):
                    actual=audit.decode(data(commands[unit+'-'+mode+'-'+str(i)]['stdout']))
                    audit.same(actual,codec.native_literal(row,'result'),'independent frozen70 complete native physical/events/custody/sentinels')
                    expected.append(dict(backend='native',unit=unit,mode=mode,history=row['id'],actual=actual))
                retired.append(('$RUN_ROOT/'+unit+'/native-'+mode,unit+'-'+mode+'-'+str(len(literals))))
    audit.same(r['observations'],expected,'70 cached observations/independent order')
    need(len(r['cleanup'])==len(r['followthrough_ELFs'])==6,'six retirement records')
    for cleanup,elf,(path,after) in zip(r['cleanup'],r['followthrough_ELFs'],retired):
        audit.same([cleanup[k] for k in ('path','after','removed','absent','consumers','bytes')],
            [path,after,True,True,[],elf['bytes']],'safe retirement identity/settlement')
        audit.same(elf['path'],path,'retired ELF association')
        p=root/path.removeprefix('$RUN_ROOT/');need(not p.exists() and not p.is_symlink(),'ELF payload/leftover')
    audit.same(sum(x['allocated_bytes'] for x in r['cleanup']),147456,'retired allocated bytes')
    return dict(status='passed-independent-frozen70-observations-and-recorded-retirements',commands=70,streams=streams,
        retained_records=len(files),physical_members=len(actual_files),Reference=10,native=14,retirements=6,allocated_bytes=147456,runtime_authority=False)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=PhysicalPath,required=True);a=p.parse_args()
    report=dict(status='running-saved-restored-inspection',reader_optimize=sys.flags.optimize,failures=[])
    try:
        audit,ns,facade,projection=prepare();report['source_projection']=projection
        report['prerequisites']=inspect_prerequisites(audit,ns,facade);report['followthrough70']=inspect70(audit,ns)
        report.update(status='passed-saved-restored-inspection',limits='No target/build/compiler/provider execution. Saved-only path and inode adaptation; not an independent full58 semantic auditor and no runtime/edit authority.')
    except BaseException as error:
        report['status']='failed-saved-restored-inspection';report['failures'].append(dict(type=type(error).__name__,message=str(error)))
        a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');raise
    a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(report['status']);return 0


if __name__=='__main__':raise SystemExit(main())
