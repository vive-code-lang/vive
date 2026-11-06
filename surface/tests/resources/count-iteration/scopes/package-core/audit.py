#!/usr/bin/env python3
"""Read relocated selected9 evidence. Only file/Git reads; no language actors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import stat
import subprocess
import sys
from types import ModuleType

sys.dont_write_bytecode=True
SOURCE='0bb7d3918f2213da4be40626d1f3fe17dc5c2e16'
CORE='05ad2fed8e279e9b926bccc8fe9a81570b0bee60'
TREE='75887cfbc08c3e317a45636e55c1718166479680'
FREEZE='f3cb7d33855962721d2688f31f51b149fbf98efc'
ADDITIONS='efd1f1aab842eac7f785db048dfd2630e1da3c73'
PROVIDERS='d36702a1ae9e5620c516fc8e87aa2e2b0776ca2d'
READER='7a9aa1b858579e54110695b1252e3bf868365551'
ADAPTER='5d082c9142a4f1dfafbf8233c9741bfcb844e050'
LEASE='993cda54ee037bbaecbc3218a420cca9afa21a2e'
TRANSPORT='d9cefe1b98b08d908433bfe20e99a087be62404a'
PACKET='surface/tests/resources/count-iteration/scopes/'
SELECTED=['R06-work-err0-close-err9','R08-work-err7-close-err0','R11-zero-trip-skips-body-trap',
    'R12-continue-advances-once','R14-consuming-return-bypasses-latch','R31-retained-worker-error-close0',
    'L02-renamed-lease-primary0-release9','A02-retained-worker-trap-before-read','A04-local-mutation-preserves-captured-count']
COUNTS=dict(version=2,**{'Source-check':10},api=10,emit=20,admit=58,snapshot=58,
    Reference=28,**{'grant-denial':60},export=20,build=60,native=108)
TARGETS=['Vive','vive','nativeC','nativeRust','nativeOwn','declarations','packageCore']
MODES=('O0','O2','sanitized')


def require(value,message):
    if not value:raise ValueError(message)


def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)
def same(actual,expected,message):require(canonical(actual)==canonical(expected),message)


def decode(text):
    def pairs(items):
        result={}
        for key,value in items:
            require(key not in result,'duplicate JSON key');result[key]=value
        return result
    def bad(value):raise ValueError('unexpected JSON number '+value)
    return json.loads(text,object_pairs_hook=pairs,parse_float=bad,parse_constant=bad)


class Git:
    def __init__(self,repo):self.repo=repo;self.cache={}
    def read(self,*args):
        require(args[0] in ('show','rev-parse'),'only source Git reads allowed')
        if args not in self.cache:
            p=subprocess.run(['git',*args],cwd=self.repo,text=True,capture_output=True,timeout=30)
            require(p.returncode==0 and not p.stderr,'missing immutable Git source')
            self.cache[args]=p.stdout
        return self.cache[args]
    def text(self,revision,path):return self.read('show',revision+':'+path)


def mapped(artifacts,label):
    require(type(label) is str and label.startswith('$RUN_ROOT/'),'artifact path is not run-relative')
    part=Path(label[len('$RUN_ROOT/'):]);require(not part.is_absolute() and '..' not in part.parts,'artifact traversal')
    path=artifacts/part;require(path.resolve()==path,'redirected artifact path')
    return path


def metadata(interface,arity,style,codec):
    codec.check_core_abi(interface,arity)
    p=next(p for p in interface['procedures'] if p['name']=='surface_export')
    marks=[f.get('valueInput') for f in p['formals']]
    require(all(m is True for m in marks[:arity]) if style=='inline' else
        all(m is None or m is False for m in marks[:arity]),'changed inline/shared valueInput contract')
    require(all(m is None or m is False for m in marks[arity:]),'output marked valueInput')
    return dict(style=style,input_words=arity,output_words=2,valueInput=marks)


def read(report,repo,origin=None):
    report=report.absolute();artifacts=report.parent
    require(report.resolve()==report and report.name=='report.json' and stat.S_ISREG(report.lstat().st_mode),'canonical receipt required')
    data=decode(report.read_text());git=Git(repo)
    same([data.get(k) for k in ('format','status','phase','source_revision','core_tools_built_from','actual_core_tools_built_from','fixture_revision')],
        ['selected9-package-Core-Surface-compatibility-1','passed-selected9-Surface-package-Core-compatibility',
         'selected9-package-Core-ordinary-Surface-compatibility',SOURCE,CORE,CORE,FREEZE],'wrong/incomplete selected9 receipt pins')
    require(data.get('first_failure') is None and data.get('failures')==[] and data.get('remaining_outputs')==[],'failed or unretired receipt')
    same(data['selected_ids'],SELECTED,'different selected histories')
    review=data['core_source_review']
    same([review['revision'],review['core_tree'],review['incoming_package_review'],review['incoming_tip']],
        [CORE,TREE,'4bbe67c9b3fc8ce5078574ce997d6e4218675ecc','884d683c46468904ba7755fe6d34b9b318ae0955'],'different package source review')
    for pin in (SOURCE,CORE):same(git.read('rev-parse',pin+':core').strip(),TREE,'different actual Core tree')
    same({k:data['old_prerequisite_pins'][k] for k in ('Reader','Lease','transport')},
        dict(Reader=ADAPTER,Lease=LEASE,transport=TRANSPORT),'old prerequisite producing pins changed')
    build=decode(mapped(artifacts,'$RUN_ROOT/prerequisites/actual-Core-build.json').read_text())
    same([build.get(k) for k in ('status','source_revision','actual_core_tools_built_from','core_tree','targets','failures')],
        ['built-current-integrated-Core',CORE,CORE,TREE,TARGETS,[]],'wrong seven-target build receipt')
    require(len(build['commands'])==7 and [c['target'] for c in build['commands']]==TARGETS and all(
        c['outcome']=='completed' and type(c['returncode']) is int and c['returncode']==0 for c in build['commands']),
        'incomplete seven-target build')
    target=Path(build['target_directory']);require(target.is_absolute() and target.parts[-3:]==('core','.lake','build'),'unbound producing root')
    original=target.parent.parent.parent
    if origin is not None:same(str(original),str(origin.absolute()),'explicit producing root differs from captured build')
    relative=Path(data['artifacts_relative'])
    require(not relative.is_absolute() and '..' not in relative.parts and relative.parts[0]=='.local','unsafe original run basis')
    old_out=original/relative
    def norm(text):return text.replace(str(old_out),'$RUN_ROOT').replace(str(original),'$VIVE_ROOT')
    files={}
    require(len(data['files'])==119,'missing retained file records')
    for row in data['files']:
        path=mapped(artifacts,row['path']);info=path.lstat()
        require(row['path'] not in files and row['mode']=='0644' and stat.S_ISREG(info.st_mode) and
            stat.S_IMODE(info.st_mode)==0o644,'unsafe/duplicate retained file')
        same(norm(path.read_text()),row['text'],'retained file text differs after relocation');files[row['path']]=row['text']
    actual=[]
    for path in artifacts.rglob('*'):
        require(not path.is_symlink() and path.resolve()==path,'redirected artifact tree')
        if path.is_file():actual.append('$RUN_ROOT/'+path.relative_to(artifacts).as_posix())
    same(sorted(actual),sorted([*files,'$RUN_ROOT/report.json']),'extra/missing raw member or leftover binary')
    for name,pin,status in [('Reader-raw-qualified.json',ADAPTER,'passed-direct-raw-leaf-controls'),
        ('Lease-raw-qualified.json',LEASE,'passed-fresh-Lease-direct-raw-leaf-controls'),
        ('typed-transport-qualified.json',TRANSPORT,'passed-typed-Result-observer-transport')]:
        prereq=decode(files['$RUN_ROOT/prerequisites/'+name])
        same([prereq['source_revision'],prereq['status'],prereq['failures']],[pin,status,[]],'different prerequisite receipt')
    for item in data['source_inputs']:
        require(re.fullmatch('[0-9a-f]{40}',item['revision']) and not Path(item['path']).is_absolute() and
            '..' not in Path(item['path']).parts,'unsafe Git input')
        same(item['blob'],git.read('rev-parse',item['revision']+':'+item['path']).strip(),'changed Git input blob')
        same(item['text'],norm(git.text(item['revision'],item['path'])),'input text differs from its Git pin')
    for path,identity in data['source_objects'].items():
        same(identity,git.read('rev-parse',SOURCE+':'+path).strip(),'producing Source object differs')
    for name,pin,path in [('original34.json',FREEZE,PACKET+'matrix.json'),('additive5.json',ADDITIONS,PACKET+'additions/matrix.json')]:
        same(files['$RUN_ROOT/inputs/'+name],git.text(pin,path),'frozen literal packet changed')
    for label,pin,path in [('providers/reader.vive',READER,'surface/tests/resources/count-iteration/preserved/provider.vive'),
        ('providers/lease.vive',PROVIDERS,PACKET+'providers/lease.vive'),('transport/result.c',TRANSPORT,PACKET+'transport/result.c')]:
        same(files['$RUN_ROOT/'+label],norm(git.text(pin,path)),'frozen provider/transport file differs')
    codec=ModuleType('_selected9_restore_pure_codec');codec.__file__=str(repo/PACKET/'runtime_codecs.py')
    exec(git.text(SOURCE,PACKET+'runtime_codecs.py'),codec.__dict__)
    all_rows=codec.rows(decode(git.text(FREEZE,PACKET+'matrix.json')),decode(git.text(ADDITIONS,PACKET+'additions/matrix.json')))
    selected={r['id']:r for r in all_rows if r['id'] in SELECTED}
    require(len(selected)==9 and sum(r['cohort']=='original34' and r['provider_kind']=='reader' for r in selected.values())==6 and
        sum(r['provider_kind']=='lease' for r in selected.values())==1 and sum(r['cohort']=='additive5' for r in selected.values())==2,'different selected cohort')
    cells={};units={}
    for row in selected.values():
        for policy in ('keep','replace'):
            for style in ('inline','shared'):
                unit=row['template'].removesuffix('.vive.in').replace('/','-')+'-'+policy+'-'+row['entry']+'-'+style
                cells[unit,row['id']]=(row,policy);units[unit]=(len(row['inputs']),style)
    plan=data['planned_actors'];commands=data['commands']
    require(len(plan)==len(commands)==434 and len({s['label'] for s in plan})==434,'missing/duplicate actor')
    same(dict(Counter(s['kind'] for s in plan)),COUNTS,'different declared actor counts')
    same(dict(Counter(s['subject'] for s in plan if s['kind']=='snapshot')),
        dict(client=20,projection=28,provider=4,script=6),'different snapshot subjects')
    same(data['validated_stages'],[s['label'] for s in plan],'missing validated actor')
    native_stream={};reference_stream={};meta=[];binaries=[];retire=[]
    for spec,command in zip(plan,commands):
        same([command[k] for k in ('label','kind','argv')],[spec[k] for k in ('label','kind','argv')],'declared/executed actor differs')
        same(command['cwd'],spec.get('cwd','$VIVE_ROOT'),'actor cwd differs')
        require(command['outcome']=='completed' and type(command['returncode']) is int and
            command['returncode']==(1 if spec['kind']=='grant-denial' else 0),'unexpected actor/process failure')
        kind=spec['kind'];text=command['stdout'];unit=spec.get('unit')
        if kind=='grant-denial':
            require(not text and 'requires host trust for declaring module ' in command['stderr'],'wrong grant failure')
        else:require(not command['stderr'],'unexpected successful actor diagnostic')
        if kind=='Reference':
            for value in map(decode,text.splitlines()):
                candidates=[(case,row,policy) for (u,case),(row,policy) in cells.items() if u==unit and row['inputs']==value['inputs']]
                require(len(candidates)==1,'unknown Reference input tuple');case,row,policy=candidates[0]
                same(value,codec.reference_literal(row,policy),'Reference literal/Error0/Trap/Fault differs')
                require((unit,case) not in reference_stream,'duplicate Reference observation');reference_stream[unit,case]=value
        elif kind=='native':
            key=(unit,spec['case']);require(key in cells and spec['mode'] in MODES,'unknown native cell')
            row,policy=cells[key];value=decode(text);codec.check_native(value,row,policy)
            key=(*key,spec['mode']);require(key not in native_stream,'duplicate native observation');native_stream[key]=value
            if spec['retire']:retire.append((spec['binary'],spec['label']))
        elif kind=='snapshot' and spec['subject'] in ('client','projection'):
            require(unit in units,'unknown metadata unit');arity,style=units[unit]
            meta.append(dict(label=spec['label'],path=spec['path'],actual=metadata(decode(text)['interface'],arity,style,codec)))
        elif kind=='build':binaries.append(spec['binary'])
    require(set(reference_stream)==set(cells) and set(native_stream)=={(*key,mode) for key in cells for mode in MODES},'missing observation stream cell')
    same(data['value_input_products'],meta,'style-aware metadata ledger differs');require(len(meta)==48,'missing metadata snapshots')
    seen_ref=set();seen_native=set()
    for observed in data['observations']:
        key=(observed['unit'],observed['case']);require(key in cells,'unknown observed history');row,policy=cells[key]
        same([observed['cohort'],observed['provider']],[row['cohort'],row['provider_kind']],'relabelled cohort')
        if observed['backend']=='Reference':
            require(key not in seen_ref,'duplicate Reference ledger');seen_ref.add(key)
            same(observed['actual'],reference_stream[key],'Reference ledger/stream differs')
        else:
            require(observed['backend']=='native','unknown backend');key=(*key,observed['mode'])
            require(key not in seen_native,'duplicate native ledger');seen_native.add(key)
            same(observed['actual_raw'],native_stream[key],'native ledger/stream differs')
            same(observed['actual_Result'],codec.check_native(observed['actual_raw'],row,policy),'Result2 projection differs')
    require(seen_ref==set(reference_stream) and seen_native==set(native_stream),'missing observation ledger')
    cleanup=data['cleanup'];require(len(cleanup)==len(binaries)==len(set(binaries))==60,'missing retirement')
    same([c['path'] for c in cleanup],binaries,'retired wrong binaries');same([(c['path'],c['after']) for c in cleanup],retire,'wrong retirement boundary')
    for row in cleanup:
        require(row['removed'] is True and row['absent'] is True and row['consumers']==[] and
            type(row['bytes']) is int and row['bytes']>0 and type(row['allocated_bytes']) is int and row['allocated_bytes']>0,'unsafe retirement record')
        path=mapped(artifacts,row['path']);require(not path.exists() and not path.is_symlink(),'restored binary remains')
    same(data['recovered_bytes'],sum(c['bytes'] for c in cleanup),'retirement byte total differs')
    same(data['recovered_allocated_bytes'],sum(c['allocated_bytes'] for c in cleanup),'allocated retirement total differs')
    same(data['coverage'],dict(commands=434,actor_counts=COUNTS,selected_histories=9,selected_original_Reader=6,
        selected_original_Lease=1,selected_additive=2,Reference=36,native=108,exports=20,C_builds=60,
        retirements=60,grant_refusals=60,Reference_batches=28,value_input_products=48),'different selected coverage')
    return dict(status='passed-relocated-selected9-receipt-reader',Source=SOURCE,actual_Core_build=CORE,
        actors=434,selected_histories=9,Reference=36,native=108,metadata=48,retirements=60,retained_files=119,
        limits='Saved receipt consistency only; no full independent actor/API reconstruction and no new runtime.')


def main():
    default=next((p for p in Path(__file__).resolve().parents if (p/'.git').exists()),Path.cwd())
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True)
    p.add_argument('--repo',type=Path,default=default);p.add_argument('--origin-root',type=Path)
    args=p.parse_args();print(json.dumps(read(args.report,args.repo.resolve(),args.origin_root),sort_keys=True))


if __name__=='__main__':main()
