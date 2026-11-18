"""Grounded match inference: existing record contexts plus new scalar anchors.
Prepare only by default. Existing marker callbacks/host/header stay unchanged.
"""
import argparse
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
STACK=ROOT/'surface/tests/resources/stack-four'
sys.dont_write_bytecode=True
_spec=importlib.util.spec_from_file_location('_match_inference_stack',STACK/'check.py')
stack=importlib.util.module_from_spec(_spec);sys.modules[_spec.name]=stack;_spec.loader.exec_module(stack)
require=stack.require
FROZEN=['ADOPTION.json','candidate.vive','CASES.json','control.vive','DESIGN.md','FENCES.json','OBSERVER.json','ORIGINS.json','SOURCE-MAPS.json','API-SELECTION.json','POSITIVES.json']


def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def decoded(value):
    if isinstance(value,list):return [decoded(v) for v in value]
    if isinstance(value,dict):return {k:decoded(v) for k,v in value.items()}
    if isinstance(value,str) and value.isdecimal():
        number=int(value);require(str(number)==value and 0<=number<2**64,'noncanonical word literal');return number
    return value


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['output','lake','cc']:parser.add_argument('--'+name,type=Path,required=True)
    for name in ['revision','tools-source','packet-revision']:parser.add_argument('--'+name,required=True)
    parser.add_argument('--execute',action='store_true')
    args=parser.parse_args();out=args.output.resolve()
    require(args.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],apis={},reference=[],native=[],source_maps=[],native_exports=[],artifact_comparisons=[],retired=[]);owned=[];code=1
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(out/'report.json')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in [args.revision,args.tools_source,args.packet_revision]),'full source/tool/packet commits required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source/tool pin differs')
        require(sys.platform.startswith('linux') and all(p.is_absolute() and p.is_file() for p in [args.lake,args.cc]),'Linux absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        cases=json.loads((HERE/'CASES.json').read_text());origins=json.loads((HERE/'ORIGINS.json').read_text());observer=json.loads((HERE/'OBSERVER.json').read_text());apis=json.loads((HERE/'API-SELECTION.json').read_text());authored=json.loads((HERE/'SOURCE-MAPS.json').read_text());positives=json.loads((HERE/'POSITIVES.json').read_text())['rows'];native_positives=json.loads((HERE/'NATIVE-POSITIVES.json').read_text())
        require(cases['schema']=='record-match-value-cases-1' and observer['schema']=='record-match-value-observer-1' and apis['schema']=='record-match-selected-api-1' and authored['schema']=='grounded-match-result-authored-sites-1','exact frozen/additive input schemas required')
        require(cases['treatments']=={'control':'control.vive','candidate':'candidate.vive'} and cases['arities']=={'run_pair':2,'run_nested':2,'run_effect':2},'exact treatments/selected scalar wrappers required')
        entries=list(cases['arities']);rows=cases['rows'];modes=['inline','shared'];opts=['0','2'];symbol='vive_match_effect_run'
        require(observer['native_entries']==entries and observer['export_c_symbol']==symbol and set(apis['entries'])==set(entries),'exact selected native/API entries required')
        native=ROOT/observer['native_provider'];reference=ROOT/observer['reference_provider'];trace=ROOT/observer['callback_source'];header=ROOT/observer['provider_header'];host=ROOT/observer['host']
        trace_root=ROOT/'surface/tests/modules/owning-call-arguments/trace'
        require([native,reference,trace,header]==[trace_root/'native.vive',trace_root/'reference.vive',trace_root/'trace.c',trace_root/'trace.h'] and host==ROOT/'surface/tests/scalar-match-value/effects/host.c' and observer['grant_module']==observer['native_provider'],'exact unchanged provider/reference/callback/header/host required')
        require(cases['provider']==observer['native_provider'] and cases['reference_provider']==observer['reference_provider'],'packet provider binding differs')
        roots,modules,sdk=stack.lean_project_closure();native_dependencies=stack.lean_native_dependencies(modules)
        selected=[HERE/name for name in [*FROZEN,'runtime.py','SOURCE-TRANSITIONS.json','NATIVE-POSITIVES.json']]+[STACK/'check.py',ROOT/'surface/tools/provider_snapshot.py',ROOT/'surface/vive',stack.REFERENCE,ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        selected += [ROOT/path for path in origins['references']]+[row['source'] for row in modules.values()]+[p for p in native_dependencies if '.lake' not in p.parts]
        selected=list(dict.fromkeys(selected));blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix();require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in FROZEN:
            rel=(HERE/name).relative_to(ROOT).as_posix();require((HERE/name).read_bytes()==subprocess.check_output(['git','show',args.packet_revision+':'+rel],cwd=ROOT),'frozen packet changed: '+name)
        transitions=json.loads((HERE/'SOURCE-TRANSITIONS.json').read_text())
        require(transitions['schema']=='match-result-inference-source-transitions-1' and set(transitions['paths'])=={'core/Vive/Surface/Elaboration/Expressions.lean'},'only reviewed match elaboration may transition')
        for rel,old in origins['references'].items():
            expected=transitions['paths'].get(rel,old)
            if rel in transitions['paths']:require(expected['before']==old and git('rev-parse',expected['implementation_revision']+':'+rel)==expected['git_blob'],'reviewed elaboration transition differs')
            require(hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==expected['sha256'] and blobs[rel]==expected['git_blob'],'origin/explicit transition differs: '+rel)
        require(len(rows)==len({row['id'] for row in rows})==12 and all(sum(row['entry']==entry for row in rows)==4 for entry in entries),'four contextual histories per selected entry required')
        for row in rows:
            require(row['entry'] in entries and len(row['inputs'])==2 and all(v in [0,1] for v in row['inputs']) and row['reference']['inputs']==row['inputs'],'exact two-Gate inputs required')
            literal=decoded(row['native']);require(literal['raw_words']==(literal['words'] if literal['ok'] else [18446744073709551614]),'frozen one-word publication/sentinel differs')
        require(all(sorted(row['inputs'] for row in rows if row['entry']==entry)==[[0,0],[0,1],[1,0],[1,1]] for entry in entries),'complete fixed Gate matrix required')
        site_entries={}
        for filename in cases['treatments'].values():
            lines=(HERE/filename).read_text().splitlines();starts=[]
            for i,line in enumerate(lines,1):
                if hit:=re.match(r'pub (run_pair|run_nested|run_effect)\(',line):starts.append((i,hit.group(1)))
            require({entry for _,entry in starts}==set(entries),'exact authored public entry headers required')
            for site in [s for s in authored['sites'] if s['file']==filename]:
                require(0<site['line']<=len(lines) and lines[site['line']-1].strip()==site['authored'] and 0<site['binding_column']<=len(lines[site['line']-1]) and 0<site['match_column']<=len(lines[site['line']-1]),'frozen authored site differs')
                start,entry=max((line,entry) for line,entry in starts if line<=site['line']);site_entries[(filename,site['line'])]=entry
        clients={}
        for treatment,filename in cases['treatments'].items():
            source=out/'sources'/(treatment+'.vive');source.parent.mkdir(exist_ok=True);source.write_bytes((HERE/filename).read_bytes());clients[treatment]=source
        positive_clients={};positive_rows={}
        require(len(positives)==7 and len({item['id'] for item in positives})==7 and native_positives['schema']=='grounded-match-native-positive-literals-1','seven independent positive pairs required')
        for item in positives:
            require(len(item['rows'])==2 and item['candidate']==item['control'].replace('picked:'+item['annotation']+' :=','picked :='),'positive must remove only one result annotation')
            positive_rows[item['id']]=item
            for treatment in ['control','candidate']:
                source=out/'positives'/item['id']/(treatment+'.vive');source.parent.mkdir(parents=True,exist_ok=True);source.write_text(item[treatment]);positive_clients[(item['id'],treatment)]=source
            literals=native_positives['rows'][item['id']]
            require(len(literals)==2 and all(lit['inputs']==row['inputs'] and lit['native']==dict(ok=row['reference']['ok'],words=row['reference']['words'],raw_words=row['reference']['words'] if row['reference']['ok'] else [18446744073709551614],trace=dict(tags=[],overflow=False)) for lit,row in zip(literals,item['rows'])),'prospective provider-free native literal projection differs')
        cells=[(treatment,entry,calls) for treatment in clients for entry in entries for calls in modes]
        positive_cells=[(item['id'],treatment,calls) for item in positives for treatment in ['control','candidate'] for calls in modes]
        comparisons={}
        tools={name:ROOT/'core/.lake/build/bin'/name for name in ['vive','surfaceCompiler','nativeC','declarations']};tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        artifacts=[row['artifact'] for row in modules.values()]+[p for p in native_dependencies if '.lake' in p.parts]
        watched=list(dict.fromkeys([*selected,*tools.values(),*artifacts,*clients.values(),*positive_clients.values()]))
        identities={str(path):stack.guarded_identity(path) for path in watched};stats={path:stack.stat_identity(path) for path in watched}
        def register(path):stats[path]=stack.stat_identity(path)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded tracked inputs changed')
            require(all(stack.stat_identity(path)==before for path,before in stats.items()),'guarded tool/input/artifact changed')
        environment=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def run(label,argv,expected=0):
            guard();command=list(map(str,argv));started=time.monotonic();row=dict(label=label,argv=command,cwd=str(ROOT/'core'),expected_exit=expected)
            with subprocess.Popen(command,cwd=ROOT/'core',env=environment,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-started)
            report['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(not row.get('timeout_or_interrupt') and row['exit']==expected,label+': actual exit '+str(row['exit']));guard();return stdout
        def snapshot(label,path):return stack.decode(path,json.loads(run(label,[tools['declarations'],'--snapshot',path])))
        def emit(label,source,library,entry,calls,path,expected_sites=None,cohort='main'):
            mapping=path.with_suffix('.map.json')
            options=['--core-library',library,'--core-query','compiled','--lake',args.lake] if library is not None else []
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--export-name','surface_export','--calls',calls,*options,'--output',path,'--map',mapping]);register(path);register(mapping)
            mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'actual map source differs or is empty')
            core_lines=path.read_text().splitlines();source_lines=source.read_text().splitlines()
            # Single-file maps declare their primary source once in the header.
            # Explicit per-row sources still override it for multi-file products.
            for item in mapped['mappings']:
                require(0<item['core_line']<=len(core_lines) and item['column']>0,'invalid generated origin')
                if item.get('source',mapped['source'])==source.name:require(0<item['line']<=len(source_lines),'invalid authored origin')
            if expected_sites is None:expected_sites=[site for site in authored['sites'] if site['file']==cases['treatments'][source.stem] and site_entries[(site['file'],site['line'])]==entry]
            for site in expected_sites:require(any(item.get('source',mapped['source'])==source.name and item['line']==site['line'] for item in mapped['mappings']),'selected entry lost an authored source origin')
            report['source_maps'].append(dict(label=label,cohort=cohort,treatment=source.stem,entry=entry,calls=calls,path=str(mapping),expected_sites=expected_sites,observed=mapped));save()
            run(label+'-Core',[tools['vive'],'check',path])
        denied=False
        def native_cell(cohort,treatment,entry,calls,label,directory,core,group):
            nonlocal denied
            arguments=[tools['nativeC'],'export',core,'surface_export',symbol]
            if cohort=='main' and entry=='run_effect' and not denied:
                run('missing-reachable-marker-grant',arguments,expected=1);diagnostic=report['commands'][-1]['stdout']+'\n'+report['commands'][-1]['stderr']
                require('requires host trust for declaring module' in diagnostic and str(native) in diagnostic,'wrong missing-grant refusal');denied=True
            grant=['--trust-foreign-module',native] if cohort=='main' and entry=='run_effect' else []
            generated=directory/'native.c';generated.write_text(run(label+'-native-export',[*arguments,*grant]));register(generated)
            require(re.search(r'bool\s+'+symbol+r'\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){2}uint64_t\s*\*\s*\w+\s*\)\s*\{',generated.read_text()),'actual two-input/one-output C definition differs')
            report['native_exports'].append(dict(cohort=cohort,treatment=treatment,entry=entry,calls=calls,grant=bool(grant),path=str(generated),identity=stack.identity(generated)));save()
            compared={'C':stack.identity(generated),'ELFs':{}};comparisons[(cohort,treatment,entry,calls)]=compared
            for opt in opts:
                binary=directory/('native-O'+opt);owned.append(binary)
                run(label+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',ROOT/'core/runtime','-I',header.parent,'-include',header,generated,trace,host,'-o',binary]);register(binary)
                compared['ELFs'][opt]=stack.identity(binary)
                for literal in group:
                    actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,*literal['inputs']]))
                    report['native'].append(dict(cohort=cohort,treatment=treatment,entry=entry,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(exact(actual,decoded(literal['native'])),'whole native output/raw sentinel/trace differs')
        planned=5+(1+len(entries))*len(clients)+sum(6+len(opts)*(1+sum(row['entry']==entry for row in rows)) for _,entry,_ in cells)+1+2*len(positive_clients)+sum(4+len(opts)*(1+len(positive_rows[ident]['rows'])) for ident,_,_ in positive_cells)
        limits=cases['limits']+['Twelve reused record contexts plus fourteen new pure scalar contexts give26contextual histories; repetitions produce104Reference/208native observations, not additional histories.',
            'Reference uses the unchanged pure marker stub and supplies values/refusal only; native compares actual once-only trace tags, full output/sentinel and unchanged host canaries.',
            'Only selected run_effect reaches foreign marker callbacks and must deny a missing grant once; pure run_pair/run_nested export successfully without any grant.',
            'Exact existing host/trace/header/providers remain byte-identical. Actual scalar wrapper ABI is checked, with no new compound ABI permission or blanket compound refusal.',
            'Source/SDK/tool association and cooperative guards are not clean-room build or native theorem evidence; no performance/size/token or whole-agent gain.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,frozen_cases=cases,observer=observer,origins=origins,selected_apis=apis,authored_sites=authored,positive_pairs=positives,native_positive_literals=native_positives,source_transitions=transitions,
            enumerated_counts=dict(commands=planned,expected_exit0=planned-1,expected_exit1=1,contextual_histories=len(rows)+sum(len(item['rows']) for item in positives),reused_record_histories=len(rows),new_scalar_histories=sum(len(item['rows']) for item in positives),Reference=48+2*len(modes)*sum(len(item['rows']) for item in positives),native=96+2*len(modes)*len(opts)*sum(len(item['rows']) for item in positives),source_maps=2*len(cells)+len(positive_cells),entry_mode_cells=len(cells)+len(positive_cells),ELFs=(len(cells)+len(positive_cells))*len(opts)),lean_project_roots=roots,lean_sdk_boundaries=sdk,limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='prepared',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=args.packet_revision,input_blobs=blobs,inputs=identities,limits=limits);save()
        if not args.execute:code=0;return code
        report['status']='running';save()
        run('native-provider-Core',[tools['vive'],'check',native]);run('reference-provider-Core',[tools['vive'],'check',reference]);before=snapshot('native-provider-before',native);reference_interface=snapshot('reference-provider',reference)
        def selected_shape(interface):
            matches=[p for p in interface['procedures'] if p['name']=='arg_stamp'];require(len(matches)==1,'missing or duplicate selected marker provider')
            return {k:matches[0][k] for k in ['name','params','keyParams','orderParams','formals']}
        require(exact(selected_shape(before.interface),selected_shape(reference_interface.interface)),'pure/native selected marker contracts differ')
        for treatment,source in clients.items():
            options=['--core-library',native,'--core-query','compiled','--lake',args.lake]
            checked=json.loads(run(treatment+'-Source',[ROOT/'surface/vive','check',source,*options]));require(checked['status']=='checked','Source admission summary missing');report['apis'][treatment]={}
            for entry in entries:
                literal=apis['entries'][entry];expected={**literal,'fingerprint':hashlib.sha256(json.dumps(literal,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()}
                api=json.loads(run(treatment+'-'+entry+'-API',[ROOT/'surface/vive','api',source,'--entry',entry,*options]));report['apis'][treatment][entry]=api;save();require(exact(api,expected),'whole selected-entry API differs')
        denied=False
        for treatment,entry,calls in cells:
            label=treatment+'-'+entry+'-'+calls;directory=out/'cells'/treatment/entry/calls;directory.mkdir(parents=True);group=[row for row in rows if row['entry']==entry]
            for lane,library in [('reference',reference),('native',native)]:
                core=directory/(lane+'.vive');emit(label+'-'+lane,clients[treatment],library,entry,calls,core)
                if lane=='reference':
                    observed=[json.loads(line) for line in run(label+'-Reference',[args.lake,'env','lean','--run',stack.REFERENCE,core,'surface_export',*[','.join(map(str,row['inputs'])) for row in group]]).splitlines()]
                    require(len(observed)==len(group),'incomplete Reference batch')
                    for literal,actual in zip(group,observed):
                        report['reference'].append(dict(cohort='main',treatment=treatment,entry=entry,calls=calls,id=literal['id'],observed=actual));save();require(exact(actual,literal['reference']),'whole frozen Reference tuple differs')
                    continue
                native_cell('main',treatment,entry,calls,label,directory,core,group)
        for ident,treatment in positive_clients:
            source=positive_clients[(ident,treatment)];item=positive_rows[ident];label=ident+'-'+treatment
            checked=json.loads(run(label+'-Source',[ROOT/'surface/vive','check',source]));require(checked['status']=='checked','pure positive Source admission missing')
            literal=item['api_literal'];expected={**literal,'fingerprint':hashlib.sha256(json.dumps(literal,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()}
            api=json.loads(run(label+'-API',[ROOT/'surface/vive','api',source,'--entry','run']));report['apis'][label]={'run':api};save();require(exact(api,expected),'pure positive selected API differs')
        for ident,treatment,calls in positive_cells:
            source=positive_clients[(ident,treatment)];item=positive_rows[ident];label=ident+'-'+treatment+'-'+calls;directory=out/'pure-cells'/ident/treatment/calls;directory.mkdir(parents=True);group=[]
            for index,(row,literal) in enumerate(zip(item['rows'],native_positives['rows'][ident])):group.append(dict(id=ident+':'+str(index),inputs=row['inputs'],reference=row['reference'],native=literal['native']))
            sites=[dict(file=source.name,line=index,column=1,authored=line.strip()) for index,line in enumerate(source.read_text().splitlines(),1) if re.match(r'\s*pub run\(',line) or re.search(r'\bpicked(?:\s*:[^=]+)?\s*:=\s*match',line)]
            require(len(sites)==2,'positive entry/header and match origin required')
            core=directory/'pure.vive';emit(label+'-pure',source,None,'run',calls,core,sites,ident)
            observed=[json.loads(line) for line in run(label+'-Reference',[args.lake,'env','lean','--run',stack.REFERENCE,core,'surface_export',*[','.join(map(str,row['inputs'])) for row in group]]).splitlines()];require(len(observed)==len(group),'incomplete pure Reference batch')
            for literal,actual in zip(group,observed):
                report['reference'].append(dict(cohort=ident,treatment=treatment,entry='run',calls=calls,id=literal['id'],observed=actual));save();require(exact(actual,literal['reference']),'whole frozen pure Reference tuple differs')
            native_cell(ident,treatment,'run',calls,label,directory,core,group)
        for cohort,_,entry,calls in comparisons:
            if (cohort,entry,calls) in {(row['cohort'],row['entry'],row['calls']) for row in report['artifact_comparisons']}:continue
            a=comparisons[(cohort,'control',entry,calls)];b=comparisons[(cohort,'candidate',entry,calls)]
            report['artifact_comparisons'].append(dict(cohort=cohort,entry=entry,calls=calls,C_equal=a['C']['sha256']==b['C']['sha256'],ELF_equal={opt:a['ELFs'][opt]['sha256']==b['ELFs'][opt]['sha256'] for opt in opts},control=a,candidate=b))
        require(len(comparisons)==40 and len(report['artifact_comparisons'])==20,'incomplete treatment artifact comparison matrix')
        after=snapshot('native-provider-after',native);require(exact(before.interface,after.interface) and before.revision==after.revision,'native provider changed')
        require(denied and len(report['commands'])==planned and all(row['exit']==row['expected_exit'] for row in report['commands']) and sum(row['exit']==1 for row in report['commands'])==1,'actual command stream differs')
        require((len(report['reference']),len(report['native']),len(report['source_maps']),len(owned))==(104,208,52,80),'incomplete observation/map/ELF matrix');guard()
        report.update(status='passed',counts=dict(commands=planned,exit0=planned-1,expected_exit1=1,Reference=104,native=208,source_maps=52,ELFs=80,contextual_histories=26,reused_record_histories=12,new_scalar_histories=14,artifact_comparisons=len(report['artifact_comparisons'])));code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and path.resolve().is_relative_to(out) and not path.is_symlink(),'owned ELF boundary changed');report['retired'].append(dict(path=str(path),**stack.identity(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned);require(report['retired_absent'],'owned ELF remains')
            except Exception as error:report.update(status='failed',retirement_failure=str(error));code=1
        elif owned:report['retained_outputs']=[str(path) for path in owned if path.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n');print(json.dumps({key:report.get(key) for key in ['status','failure','counts']}))
    return code


if __name__=='__main__':raise SystemExit(main())
