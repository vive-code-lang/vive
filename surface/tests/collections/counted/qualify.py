"""Guarded physical Report4 replay of frozen counted instances or one edited client."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import types
import subprocess
sys.dont_write_bytecode = True

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
CORE=ROOT/'core';HERE='surface/tests/collections/counted/'
FREEZE='07353f6a435d7b3b212a5e0edba45b09fb505722'
HISTORICAL_CORE='540c6c0c66f4e9baa93104aa3425f636ea90939b'
VECTOR='surface/tests/collections/vector/'
PROFILES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}


def require(value,message):
    if not value:raise RuntimeError(message)


def same(actual,expected,message):
    require(json.dumps(actual,sort_keys=True,allow_nan=False)==json.dumps(expected,sort_keys=True,allow_nan=False),message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def git(*args):
    result=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,check=True)
    require(not result.stderr,'Git source read wrote stderr');return result.stdout


def identity(path,hash_bytes=False):
    info=path.stat();require(stat.S_ISREG(info.st_mode),'tool/receipt is not regular')
    value=dict(requested=str(path),canonical=str(path.resolve(strict=True)),device=info.st_dev,inode=info.st_ino,
               bytes=info.st_size,mtime_ns=info.st_mtime_ns,mode=stat.S_IMODE(info.st_mode))
    if hash_bytes:value['blob']=blob(path.read_bytes())
    return value


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','core-tools-built-from','lake','cc'):parser.add_argument('--'+name,required=True)
    for name in ('build-report','out'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--baseline',action='store_true',help='Count candidate must refuse S_RESOURCE; old while still runs all32')
    parser.add_argument('--source-file',type=Path,help='Exact edited frozen candidate; requires --case-id denied-growth')
    parser.add_argument('--case-id',choices=('denied-growth',))
    parser.add_argument('--provider-file',type=Path,help='Copied std provider, with at most the frozen one-LF root edit')
    args=parser.parse_args();out=args.out.absolute()
    require(out.resolve()==out and not out.exists(),'use a fresh canonical ignored task directory');out.mkdir(mode=0o700)
    data=dict(status='running',argv=sys.argv,python=sys.executable,python_optimize=sys.flags.optimize,
        source_revision=args.source_revision,core_tools_built_from=args.core_tools_built_from,
        fixture_revision=FREEZE,mode='edited-exact-client' if args.source_file else 'closed-baseline' if args.baseline else 'qualification',commands=[],files=[],jobs=[],controls=[],cleanup=[],first_failure=None)
    owned=[];watched={};tools={};starting={};current='setup';failure=None
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(data,indent=2)+'\n');temporary.replace(out/'report.json')
    def retain(path,raw,role):
        path.parent.mkdir(parents=True,exist_ok=True);require(not path.exists(),'refuse evidence overwrite')
        path.write_bytes(raw);watched[path]=raw;data['files'].append(dict(path=str(path.relative_to(out)),bytes=len(raw),blob=blob(raw),role=role));return path
    def bind(revision,path,role):
        raw=git('show',revision+':'+path);retain(out/'inputs'/revision/path,raw,role);return raw
    def guard(full_tools=False):
        require(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        require(not git('status','--porcelain','--untracked-files=normal'),'producing checkout is dirty')
        for path,raw in watched.items():require(path.is_file() and path.read_bytes()==raw,'bound input changed: '+str(path))
        for name,path in tools.items():same(identity(path,full_tools),starting[name] if full_tools else {k:v for k,v in starting[name].items() if k!='blob'},'live tool changed: '+name)
    def retire(path):
        if not path.exists():return
        require(path.parent.is_relative_to(out) and path.is_file() and not path.is_symlink(),'unsafe native output retirement')
        active=[]
        for proc in Path('/proc').iterdir():
            if not proc.name.isdigit():continue
            try:
                if (proc/'exe').resolve()==path:active.append(int(proc.name))
            except (OSError,RuntimeError):pass
        require(not active,'owned native output still active; retain it')
        size=path.stat().st_blocks*512;path.unlink();data['cleanup'].append(dict(path=str(path.relative_to(out)),allocated_bytes=size,removed=True));save()
    save()
    try:
        require(Path(__file__).resolve()==ROOT/HERE/'qualify.py','promote and commit the reviewed receiver first')
        for pin in (args.source_revision,args.core_tools_built_from):require(re.fullmatch('[0-9a-f]{40}',pin) is not None,'use full producing/build revisions')
        require(bool(args.source_file)==bool(args.case_id) and not (args.baseline and args.source_file),'edited source/case must be paired and outside baseline mode')
        require(not args.provider_file or args.source_file,'copied provider requires exact edited client')
        copied_core=args.provider_file.absolute().parent.parent if args.provider_file else None
        guard();data['source_tree']=git('rev-parse','HEAD^{tree}').decode().strip()
        for name,arg in [('lake',args.lake),('cc',args.cc)]:
            tools[name]=Path(shutil.which(arg) or arg).absolute();require(os.access(tools[name],os.X_OK),'tool is not executable')
        for name in ('vive','declarations','nativeC'):tools[name]=CORE/'.lake/build/bin'/name
        starting.update({name:identity(path,True) for name,path in tools.items()});data['tools']=starting
        receipt=args.build_report.absolute();receipt_info=receipt.lstat()
        require(receipt.resolve(strict=True)==receipt and stat.S_ISREG(receipt_info.st_mode) and receipt_info.st_uid==os.getuid(),'unsafe build receipt path/kind/owner')
        build_raw=receipt.read_bytes();watched[receipt]=build_raw;data['build_receipt']=identity(receipt,True)
        retain(out/'prerequisites/actual-Core-build.json',build_raw,'separate-actual-Core-build-receipt');build=json.loads(build_raw)
        core_tree=git('rev-parse',args.core_tools_built_from+':core').decode().strip()
        same((build['status'],build['revision'],build['core_tree'],build['exit_code']),('passed',args.core_tools_built_from,core_tree,0),'wrong actual build receipt')
        same(build['command'],[str(tools['lake']),'build','vive','declarations','nativeC'],'wrong coherent build command')
        same(build['cwd'],str(CORE),'wrong build cwd')
        same(git('rev-parse',args.source_revision+':core').decode().strip(),core_tree,'Core differs from actual build; no implicit waiver')
        delta=git('diff','--name-only',HISTORICAL_CORE,args.core_tools_built_from,'--','core').decode().splitlines()
        require(all(p in ('core/spec/SPEC.md','core/spec/SPEC.html') for p in delta),'historical Core delta exceeds reviewed docs')
        retain(out/'prerequisites/historical-Core-delta.patch',git('diff',HISTORICAL_CORE,args.core_tools_built_from,'--','core'),'explicit-reviewed-doc-only-Core-delta')
        data['build_boundary']='Completed coherent build receipt plus exact current Core tree/live binary identities; not cryptographic build correspondence or native refinement.'
        helper='surface/tests/cross_layer/processes.py';raw=bind(args.source_revision,helper,'bounded-owned-process-helper')
        process_module=types.ModuleType('_counted_processes');exec(compile(raw,str(ROOT/helper),'exec',dont_inherit=True,optimize=sys.flags.optimize),process_module.__dict__)
        env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR')}
        env.update(PATH=str(tools['lake'].parent)+os.pathsep+env.get('PATH',''),LC_ALL='C',TZ='UTC',
            ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')
        def run(label,argv,code=0,stdin=None):
            nonlocal current
            current=label;guard();directory=out/'commands'/(str(len(data['commands'])).zfill(4)+'-'+label);directory.mkdir(parents=True)
            row=dict(label=label,argv=list(map(str,argv)),cwd=str(CORE),outcome='attempted',expected_exit=code,
                environment={k:env[k] for k in ('LC_ALL','TZ','ASAN_OPTIONS','UBSAN_OPTIONS')})
            data['commands'].append(row);save()
            if stdin is not None:(directory/'stdin.txt').write_text(stdin)
            try:result=process_module.run_process(row['argv'],cwd=CORE,stdin=stdin,timeout=300,env=env)
            except BaseException as error:
                for key in ('stdout','stderr'):
                    value=getattr(error,key,None) or b'';(directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
                row.update(outcome=type(error).__name__);save();raise
            (directory/'stdout.txt').write_text(result.stdout);(directory/'stderr.txt').write_text(result.stderr)
            row.update(outcome='completed',returncode=result.returncode);save();guard()
            require(result.returncode==code,label+': wrong process exit')
            if code==0:require(not result.stderr,label+': unexpected stderr/diagnostics')
            return result.stdout if code==0 else result
        def snapshot(label,path):
            value=json.loads(run(label,[tools['declarations'],'--snapshot',path]))
            require(type(value) is dict and set(value)=={'version','entry','sources','interface'},'incomplete actual snapshot')
            same((value['version'],value['entry']),(1,str(path.resolve())),'wrong snapshot root')
            require(type(value['interface']) is dict and type(value['sources']) is list and value['sources'],'invalid complete provider interface/closure')
            seen=[]
            for name,text in value['sources']:
                p=Path(name);require(p.is_absolute() and p.resolve()==p and p not in seen,'noncanonical/duplicate snapshot dependency');seen.append(p)
                raw=text.encode('utf-8');require(p.read_bytes()==raw,'snapshot differs from actual dependency bytes')
                if copied_core is not None and p.is_relative_to(copied_core):
                    relative=p.relative_to(copied_core).as_posix();expected=git('show',args.source_revision+':core/'+relative)
                    require(raw==expected or (p==args.provider_file.absolute() and raw==b'\n'+expected),'copied provider differs beyond frozen LF neighbor')
                elif p.is_relative_to(out):require(watched.get(p)==raw,'generated closure differs from owned emitted bytes')
                elif p.is_relative_to(ROOT):require(git('show',args.source_revision+':'+p.relative_to(ROOT).as_posix())==raw,'provider source differs from producing Git object')
                else:raise RuntimeError('unexpected external closure source')
                if p not in watched:
                    watched[p]=raw;copy=out/'inputs/provider-closure'/(blob(raw)+'.vive')
                    if not copy.exists():retain(copy,raw,'actual-full-provider-closure')
                    else:require(copy.read_bytes()==raw,'closure object collision')
            same(str(seen[0]),str(path.resolve()),'snapshot closure root is not first')
            return value
        packet_raw=bind(FREEZE,HERE+'cases.json','frozen-independent-counted-packet');packet=json.loads(packet_raw)
        same((packet['abi']['entry'],packet['abi']['inputs'],packet['abi']['outputs'],packet['abi']['trap_sentinels']),
             ('run',['count','seed','capacity','guard'],4,[987654321,987654322,987654323,987654324]),'Report4 input/output/sentinel contract changed')
        candidate=bind(FREEZE,HERE+'candidate.vive','frozen-count-candidate');bind(FREEZE,HERE+'CONTRACT.md','frozen-contract')
        old=packet['original32'];original_raw=bind(old['git'],old['path'],'complete-unmodified-original32');require(blob(original_raw)==old['blob'],'original32 blob changed')
        original=json.loads(original_raw);rows=original['cases'];same([c['id'] for c in rows],old['ids'],'original32 inventory changed');require(len(rows)==32,'not original32')
        same(original['controls'],old['wrong_code_controls'],'original wrong-code controls changed')
        seed=packet['candidate'];while_raw=bind(seed['seed_git'],seed['seed_path'],'distinct-frozen-old-while');require(blob(while_raw)==seed['seed_blob'],'while seed changed')
        observer=bind(seed['seed_git'],VECTOR+'observer.c','exact-independent-physical-Report4-observer');require(blob(observer)=='31e72c22b7bc07acd89eeb94f4cfa1252c05d97b','physical observer changed')
        reference=bind(args.source_revision,VECTOR+'Reference.lean','current-checked-frontend-Reference-observer');require(blob(reference)=='feb0219f49073015a38a17113385f517eb8a93a1','review changed Reference observer before using it')
        ref_path=retain(out/'Reference.lean',reference,'executed-Reference-source');retain(out/'inputs/qualify.py',git('show',args.source_revision+':'+HERE+'qualify.py'),'producing-receiver')
        provider=args.provider_file.absolute() if args.provider_file else ROOT/seed['provider']
        require(provider.resolve()==provider and provider.is_file(),'redirected provider')
        if copied_core is not None:require(provider.relative_to(copied_core).as_posix()=='std/owned_vector.vive','copied provider must preserve checked std path')
        run('provider-admit',[tools['vive'],'check',provider]);before=snapshot('provider-before',provider)
        run('cc-version',[tools['cc'],'--version']);run('lean-version',[tools['lake'],'env','lean','--version'])
        public=[sys.executable,'-I','-S','-B','-X','pycache_prefix='+str(out/'unused-pyc'),*(['-O'] if sys.flags.optimize else []),ROOT/'surface/vive']
        library=['--core-library',provider,'--lake',tools['lake'],'--core-query','compiled']
        source_while=retain(out/'sources/while.vive',while_raw,'old-while-runtime-control')
        source_count=retain(out/'sources/candidate.vive',candidate,'counted-candidate')
        if args.baseline:
            refused=run('closed-candidate',[*public,'check',source_count,*library],2)
            require(not refused.stdout,'refused candidate wrote stdout');same(json.loads(refused.stderr)['diagnostic']['code'],'S_RESOURCE','wrong closed baseline refusal')
        if args.source_file:
            selected=args.source_file.absolute()
            require(selected.resolve()==selected and selected.is_file() and selected.read_bytes()==candidate,'edited source differs from entire frozen candidate')
            watched[selected]=candidate
            selected_case=next(c for c in rows if c['id']==args.case_id)
            data['edited_handoff']=dict(source=str(selected),source_blob=blob(candidate),provider=str(provider),case_id=args.case_id,classification='one existing literal; not a new holdout')
            jobs=[('edited-client',selected,[selected_case],False)]
        else:
            jobs=[('while',source_while,rows,True)]
            if not args.baseline:
                jobs.append(('candidate',source_count,rows,True));accepted={c['id']:c for c in packet['accepted']}
                require(len(accepted)==7,'changed seven additions')
                for case in packet['accepted']:
                    text=candidate.decode();changes=accepted[case['same_edits_as']].get('edits',[]) if 'same_edits_as' in case else case.get('edits',[])
                    for edit in changes:
                        count=edit.get('occurrences',1);require(text.count(edit['old'])==count,'frozen edit does not apply exactly');text=text.replace(edit['old'],edit['new'],count)
                    if 'helper_before_run' in case:
                        require(text.count('pub run(')==1,'ambiguous helper insertion');text=text.replace('pub run(',case['helper_before_run']+'pub run(',1)
                    if 'outputs_after' in case:same(case['outputs_after'],packet['abi']['trap_sentinels'],'trap sentinel contract changed')
                    jobs.append((case['id'],retain(out/'sources'/(case['id']+'.vive'),text.encode(),'frozen-additive-source'),[case],False))
        def expected_reference(case):
            return {k:case['expected'][k] for k in ('status','words','allocation_attempts')}|dict(elements_held=0,fault=None)
        def reference_run(label,path,cases):
            arguments=[','.join(map(str,c['inputs']))+'/'+str(c.get('deny_allocation',-1)) for c in cases]
            result=[json.loads(line) for line in run(label,[tools['lake'],'env','lean','--run',ref_path,path,*arguments]).splitlines()]
            same(len(result),len(cases),'Reference case count differs');return result
        def native(label,path,cases,flags):
            directory=out/'native'/label;directory.mkdir(parents=True);binary=directory/'observe';owned.append(binary)
            unit=run(label+'-export',[tools['nativeC'],'export',path,'surface_export','vive_vector'])
            retain(directory/'unit.c',unit.encode(),'actual-typed-C-export');retain(directory/'observer.c',observer,'unaltered-physical-observer')
            run(label+'-cc',[tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types','-I',CORE/'runtime',directory/'observer.c','-o',binary])
            stdin=''.join(' '.join(map(str,c['inputs']+[c.get('deny_allocation',-1)]))+'\n' for c in cases)
            result=[json.loads(line) for line in run(label,[binary],stdin=stdin).splitlines()]
            same(len(result),len(cases),'native case count differs');retire(binary);return result
        api_control=None
        for ident,source,cases,mutate in jobs:
            checked=json.loads(run(ident+'-check',[*public,'check',source,*library]));same((checked['status'],checked['core_admission']),('checked','not-run'),'Source did not check normally')
            api=json.loads(run(ident+'-api',[*public,'api',source,'--entry','run',*library]))
            same(api['functions'],dict(run=dict(parameters=[['count','Count'],['seed','Item'],['capacity','Count'],['guard','Bool']],result='Report')),'wrong public Report4 entry contract')
            same(api['sums']['Report'],packet['abi']['Report'],'wrong Report alternatives')
            if api_control is None:api_control=api
            else:same(api,api_control,'count/additive API differs from frozen while')
            for strategy in ('inline','shared'):
                label=ident+'-'+strategy;path=out/'core'/(label+'.vive');path.parent.mkdir(exist_ok=True)
                run(label+'-emit',[*public,'emit-core-export',source,'--entry','run','--calls',strategy,*library,'--output',path]);watched[path]=path.read_bytes()
                data['files'].append(dict(path=str(path.relative_to(out)),bytes=len(watched[path]),blob=blob(watched[path]),role='actual-emitted-Core'))
                run(label+'-admit',[tools['vive'],'check',path]);snapshot(label+'-snapshot',path)
                ref=reference_run(label+'-reference',path,cases);same(ref,[expected_reference(c) for c in cases],'complete Reference observation differs')
                record=dict(id=label,cases=[c['id'] for c in cases],reference=ref,native={});data['jobs'].append(record);save()
                for profile,flags in PROFILES.items():
                    observed=native(label+'-'+profile,path,cases,flags);same(observed,[c['expected'] for c in cases],'complete allocation/value/trap native oracle differs')
                    record['native'][profile]=observed;save()
                if not mutate:continue
                for mutation,case_id in original['controls'].items():
                    text=path.read_text();operation='pop' if mutation=='wrong-pop' else 'push'
                    matches=list(re.finditer(r'call vector_'+operation+r'<word> (\w+) (\w+) -> (\w+) (\w+)',text));require(len(matches)==1,'ambiguous actual Core mutation site')
                    owner,item,ok,err=matches[0].groups();branch=ok if operation=='pop' else err;target='counted_mutation_done'
                    require(target not in text and text.count(branch+':\n')==1,'ambiguous fresh mutation label')
                    instruction='  set '+item+' 0\n' if operation=='pop' else '  call vector_clear<word> '+owner+' -> '+target+' '+target+'\n'+target+':\n'
                    changed=retain(out/'core'/(label+'-'+mutation+'.vive'),text.replace(branch+':\n',branch+':\n'+instruction,1).encode(),'real-wrong-Core-program')
                    name=label+'-'+mutation;run(name+'-admit',[tools['vive'],'check',changed]);snapshot(name+'-snapshot',changed)
                    case=next(c for c in cases if c['id']==case_id);wrong_words=[0,0,0,1] if operation=='pop' else [2,0,0,0]
                    actual_ref=reference_run(name+'-reference',changed,[case])[0];actual_native=native(name,changed,[case],PROFILES['O2'])[0]
                    same(actual_ref,expected_reference(case)|dict(words=wrong_words),'wrong-Core Reference control differs outside intended result')
                    same(actual_native,case['expected']|dict(words=wrong_words),'wrong-Core physical control changed other expected fields')
                    require(actual_native!=case['expected'],'wrong program escaped complete literal oracle')
                    data['controls'].append(dict(id=name,admitted=True,detected=True,reference=actual_ref,native=actual_native));save()
        same(snapshot('provider-after',provider),before,'complete actual provider observation changed')
        reference_count=sum(len(j['reference']) for j in data['jobs'])
        native_count=sum(len(v) for j in data['jobs'] for v in j['native'].values())
        same((len(data['jobs']),len(data['controls']),reference_count,native_count),
             (2,0,2,6) if args.source_file else (2,4,64,192) if args.baseline else (18,8,142,426),
             'incomplete emitter/control/runtime inventory')
        guard(True);data.update(status='passed-exact-edited-counted-client-runtime' if args.source_file else 'passed-closed-while-runtime-baseline' if args.baseline else 'passed-counted-closed-instance-runtime',
            reference_count=reference_count,native_count=native_count,
            limits='Original32 complete fields and separately authored7; C physical assertions enforce unpublished trap sentinels. No exercised release-refusal, generic resource/default/ABI change, native refinement, token/performance/whole-agent result. No Rust output or new Core build by this runner; Source compiled queries retain their normal Lake refresh.')
        if args.source_file:data['limits']='One existing denied-growth literal on the exact edited frozen candidate and checked copied std closure; only one prepended LF is admitted at the provider root. Not original32/additive7 execution, a new holdout, native refinement or a cost/performance result.'
    except BaseException as error:
        failure=error;data.update(status='failed',first_failure=dict(stage=current,type=type(error).__name__,message=str(error)));raise
    finally:
        try:
            for binary in owned:retire(binary)
            data['remaining_native_outputs']=[str(p) for p in owned if p.exists()]
            data['recovered_allocated_bytes']=sum(c['allocated_bytes'] for c in data['cleanup'])
        except BaseException as error:
            data['retirement_failure']=dict(type=type(error).__name__,message=str(error));data['status']='failed'
            if data['first_failure'] is None:data['first_failure']=dict(stage='retirement',type=type(error).__name__,message=str(error))
        save()
        if failure is None:require(data['status']!='failed','retirement failed; inspect first saved failure')


if __name__=='__main__':main()
