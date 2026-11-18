"""Modular compound scopes: canonical worker cleanup, public relays and real file events.
Prepare only unless --execute is supplied. No callback/header/source rewriting.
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

sys.dont_write_bytecode=True
PACKET='33b70a86ad18f4b170d7c855f66a0cd179b61009'


def exact(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['root','output','lake','cc']:parser.add_argument('--'+name,type=Path,required=True)
    for name in ['revision','tools-source','implementation-revision','lowering-revision','contract-revision','packet-revision']:parser.add_argument('--'+name,required=True)
    parser.add_argument('--execute',action='store_true')
    args=parser.parse_args();ROOT=args.root.resolve();HERE=ROOT/'surface/tests/resources/modular-compound-scopes';STACK=HERE.parent/'stack-four';out=args.output.resolve()
    helper=importlib.util.spec_from_file_location('_compound_scoped_helpers',STACK/'check.py');stack=importlib.util.module_from_spec(helper);sys.modules[helper.name]=stack;helper.loader.exec_module(stack);require=stack.require
    require(args.output.is_absolute() and out!=Path('/tmp') and out.is_relative_to('/tmp'),'fresh absolute /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',commands=[],apis={},reference=[],native=[],provider_models=[],native_exports=[],source_maps=[],retired=[]);owned=[];code=1
    def save():
        temporary=out/'report.tmp';temporary.write_text(json.dumps(report,indent=2)+'\n');temporary.replace(out/'report.json')
    def git(*argv):return subprocess.check_output(['git',*argv],cwd=ROOT,text=True).strip()
    try:
        require(all(re.fullmatch('[0-9a-f]{40}',v) for v in [args.revision,args.tools_source,args.implementation_revision,args.lowering_revision,args.contract_revision,args.packet_revision]),'full source/tool/packet commits required')
        require(args.packet_revision==PACKET,'exact canonical modular packet required')
        require(git('rev-parse','HEAD')==args.revision and git('rev-parse',args.tools_source)==args.tools_source,'source/tool pin differs')
        require(all(p.is_absolute() and p.is_file() for p in [args.lake,args.cc]),'absolute prebuilt Lake/system CC required')
        require(not args.cc.resolve().is_relative_to(ROOT),'system CC required outside repository outputs')
        cases=json.loads((HERE/'CASES.json').read_text());origins=json.loads((HERE/'ORIGINS.json').read_text());observer=json.loads((HERE/'OBSERVER.json').read_text());apis=json.loads((HERE/'API-SELECTION.json').read_text());transport=json.loads((HERE/'TRANSPORT.json').read_text())
        FROZEN=git('ls-tree','-r','--name-only',PACKET,'--',str(HERE.relative_to(ROOT))).splitlines();require(len(FROZEN)==14,'original fourteen-file modular packet required');contracts_files=[HERE/name for name in ['ORIGINS.json','OBSERVER.json','SOURCE-MAPS.json','TRANSPORT.json','LOWERING-ADOPTION.json']]
        require(all(path.read_bytes()==subprocess.check_output(['git','show',args.contract_revision+':'+str(path.relative_to(ROOT))],cwd=ROOT) for path in contracts_files),'frozen additive contracts differ')
        require(cases['schema']=='modular-compound-scopes-prospective-cases-1' and set(cases['treatments'])=={'control','candidate'},'exact frozen Source treatments required')
        entries=['record_keep','record_replace','named_keep','named_replace'];pairs=observer['pairs']
        require(list(observer['exports'])==entries and set(pairs)=={'record','named'},'four exports/two observer pairs required')
        for entry in entries:require(observer['exports'][entry]==dict(core_export='modular_'+entry,c_symbol='vive_modular_'+entry),'exact concrete export binding required')
        for shape in pairs:require(pairs[shape]['entries']==[shape+'_keep',shape+'_replace'] and pairs[shape]['compile_defines']==['vive_stack408_run3=vive_modular_'+shape+'_keep','vive_stack408_run4=vive_modular_'+shape+'_replace'],'only unchanged legacy selectors/symbol substitutions allowed')
        provider=ROOT/cases['provider'];host=ROOT/observer['observer'];headers=[ROOT/observer['provider_header'],ROOT/observer['caller_header']]
        require(provider==STACK/'library.vive' and observer['trust_foreign_module']==cases['provider'] and host==STACK/'observer.c' and headers==[STACK/'PROVIDERS.h',STACK/'CALLER.h'],'exact unchanged provider/host/header paths required')
        roots,modules,sdk=stack.lean_project_closure()
        native_dependencies=stack.lean_native_dependencies(modules)
        selected=[ROOT/name for name in FROZEN]+contracts_files+[STACK/'check.py',ROOT/'surface/tools/provider_snapshot.py',ROOT/'surface/vive',stack.REFERENCE,ROOT/'core/lean-toolchain',*sorted((ROOT/'core/runtime').rglob('*.h'))]
        selected += [ROOT/path for path in origins['references']]+[row['source'] for row in modules.values()]+[p for p in native_dependencies if '.lake' not in p.parts]
        selected=list(dict.fromkeys(selected));blobs={}
        for path in selected:
            rel=path.relative_to(ROOT).as_posix();require(path.read_bytes()==subprocess.check_output(['git','show',args.revision+':'+rel],cwd=ROOT),'tracked input differs: '+rel);blobs[rel]=git('rev-parse',args.revision+':'+rel)
        for name in FROZEN:
            rel=name;require((ROOT/name).read_bytes()==subprocess.check_output(['git','show',PACKET+':'+rel],cwd=ROOT),'frozen packet changed: '+name)
        transition_paths=['core/Vive/Surface/Ownership/Check.lean']
        require(origins['implementation_transition_paths']==transition_paths and len(origins['references'])==22,'one Check route transition and separate reviewed Lower fix only')
        transitions=dict(schema='compound-failure-scope-transitions-1',paths={})
        for rel in transition_paths:
            data=subprocess.check_output(['git','show',args.implementation_revision+':'+rel],cwd=ROOT);transitions['paths'][rel]=dict(before=origins['references'][rel],implementation_revision=args.implementation_revision,git_blob=git('rev-parse',args.implementation_revision+':'+rel),sha256=hashlib.sha256(data).hexdigest())
        lowering=json.loads((HERE/'LOWERING-ADOPTION.json').read_text());lower_path='core/Vive/Surface/Ownership/Lower.lean'
        require(lowering['schema']=='modular-compound-lowering-adoption-1' and lowering['path']==lower_path and lowering['before']==origins['references'][lower_path],'exact additive ordinary lowering correction required')
        edit=lowering['exact_edit'];original=subprocess.check_output(['git','show',origins['source_revision']+':'+lower_path],cwd=ROOT);require(original.count(edit['before'].encode())==edit['occurrences']==1,'original qualified-Err correction site differs')
        corrected=original.replace(edit['before'].encode(),edit['after'].encode(),1);actual_lower=subprocess.check_output(['git','show',args.lowering_revision+':'+lower_path],cwd=ROOT);require(actual_lower==corrected,'Lower transition differs from the one reviewed ordinary modular Err fix')
        transitions['paths'][lower_path]=dict(before=lowering['before'],implementation_revision=args.lowering_revision,git_blob=git('rev-parse',args.lowering_revision+':'+lower_path),sha256=hashlib.sha256(actual_lower).hexdigest())
        for rel,old in origins['references'].items():
            expected=transitions['paths'].get(rel,old)
            require(hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==expected['sha256'] and blobs[rel]==expected['git_blob'],'origin/explicit transition differs: '+rel)
        model_spec=importlib.util.spec_from_file_location('_scoped_provider_model',ROOT/observer['pure_model'])
        model=importlib.util.module_from_spec(model_spec);model_spec.loader.exec_module(model)
        rows=json.loads(json.dumps(cases['rows']));modes=['inline','shared'];opts=['0','2']
        require(len(rows)==len({row['id'] for row in rows})==8,'eight exact inherited histories required')
        normalized={row['id']:row for row in transport['rows']};require(set(normalized)=={row['id'] for row in rows},'complete frozen tuple projection required')
        for row in rows:
            literal=normalized[row['id']];e=row['expected'];words=e['words'] if e['returned'] else []
            wanted=dict(id=row['id'],reference=dict(inputs=row['inputs'],ok=e['returned'],words=words,fault=None),native=dict(status='returned' if e['returned'] else 'trap',words=words,raw_words=words if e['returned'] else [987654321,987654322],events=e['events'],finalizations=e['finalizations'],live=e['live']))
            require(exact(literal,wanted),'transport changed manual inherited values/lifecycle fields')
            row.update(reference=literal['reference'],native=literal['native'],policy='keep' if row['entry'].endswith('_keep') else 'replace',observer_selector=3 if row['entry'].endswith('_keep') else 4)
            require(row['entry'] in entries and row['shape']==row['entry'].split('_')[0] and len(row['inputs'])==2 and len(model.native_args(row['provider']))==28,'exact entry/shape/provider-only input controls required')
        require(all(sum(row['entry']==entry for row in rows)==2 for entry in entries),'two inherited histories per concrete entry required')
        authored=json.loads((HERE/'SOURCE-MAPS.json').read_text())
        require(authored['schema']=='modular-compound-scopes-authored-sites-1','exact authored-origin catalogue required')
        for site in authored['sites']:
            require(site['file'] in [treatment+'/'+file for treatment in cases['treatments'] for file in ['entry.vive','worker.vive']] and site['entry'] in entries,'unknown authored origin')
            lines=(HERE/site['file']).read_text().splitlines()
            require(0<site['line']<=len(lines) and lines[site['line']-1].strip()==site['authored'] and 0<site['column']<=len(lines[site['line']-1]),'frozen authored origin differs')
        providers={json.dumps(row['provider'],sort_keys=True,separators=(',',':')):row['provider'] for row in rows}
        models={};groups=[]
        for serialized,inputs in providers.items():
            key=hashlib.sha256(serialized.encode()).hexdigest();directory=out/'models'/key;directory.mkdir(parents=True)
            path=directory/'library.vive';path.write_text(model.core(inputs));models[serialized]=dict(key=key,path=path,inputs=inputs)
        for entry in entries:
            for serialized in providers:
                group=[row for row in rows if row['entry']==entry and json.dumps(row['provider'],sort_keys=True,separators=(',',':'))==serialized]
                if group:groups.append((entry,serialized,group))
        frozen_models={item['serialized_inputs']:item for item in origins['provider_models']}
        require(set(frozen_models)==set(models),'exact frozen model map required')
        for serialized,item in models.items():
            frozen_model=frozen_models[serialized];require(item['key']==frozen_model['key'] and hashlib.sha256(item['path'].read_bytes()).hexdigest()==frozen_model['model_sha256'] and model.native_args(item['inputs'])==frozen_model['native_args'],'frozen input-only model bytes/native controls differ')
        clients={}
        for treatment,file in cases['treatments'].items():
            directory=out/'sources'/treatment;directory.mkdir(parents=True)
            for member in ['entry.vive','worker.vive']:(directory/member).write_bytes((HERE/treatment/member).read_bytes())
            clients[treatment]=directory/'entry.vive'
        cells=list(itertools.product(['control','candidate'],modes));tools={name:ROOT/'core/.lake/build/bin'/name for name in ['vive','surfaceCompiler','nativeC','declarations']}
        tools.update(lake=args.lake,lean=args.lake.parent/'lean',cc=args.cc,python=Path(sys.executable).resolve())
        artifacts=[row['artifact'] for row in modules.values()]+[p for p in native_dependencies if '.lake' in p.parts]
        watched=list(dict.fromkeys([*selected,*tools.values(),*artifacts,Path(__file__).resolve(),*[p for p in out.rglob('*') if p.is_file()]]))
        identities={str(path):stack.guarded_identity(path) for path in watched};stats={path:stack.stat_identity(path) for path in watched}
        def register(path):stats[path]=stack.stat_identity(path)
        def guard():
            require(git('rev-parse','HEAD')==args.revision,'HEAD changed')
            require(not git('status','--porcelain','--untracked-files=no','--','core','surface/compiler','surface/tools','surface/vive',*blobs),'guarded tracked inputs changed')
            require(all(stack.stat_identity(path)==before for path,before in stats.items()),'guarded tool/input/artifact changed')
        environment=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        def run(label,argv,expected=0,input_text=None):
            guard();command=list(map(str,argv));started=time.monotonic();row=dict(label=label,argv=command,cwd=str(ROOT/'core'),expected_exit=expected,stdin=input_text)
            with subprocess.Popen(command,cwd=ROOT/'core',env=environment,stdin=subprocess.PIPE if input_text is not None else subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                try:stdout,stderr=child.communicate(input=input_text,timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate();row['timeout_or_interrupt']=type(error).__name__
                row.update(exit=child.returncode,stdout=stdout,stderr=stderr,seconds=time.monotonic()-started)
            report['commands'].append(row);(out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            require(not row.get('timeout_or_interrupt') and row['exit']==expected,label+': actual exit '+str(row['exit']));guard();return stdout
        def snapshot(label,path):return stack.decode(path,json.loads(run(label,[tools['declarations'],'--snapshot',path])))
        def contracts(interface):
            actual={name:next(p['formals'] for p in interface['procedures'] if p['name']==name) for name in origins['provider_formals']};require(exact(actual,origins['provider_formals']),'actual provider acquisition/finalizer nominal/formal masks differ');return actual

        def emit(label,source,library,entry,calls,path):
            export=observer['exports'][entry]['core_export']
            mapping=path.with_suffix('.map.json')
            run(label+'-emit',[ROOT/'surface/vive','emit-core-export',source,'--entry',entry,'--export-name',export,'--calls',calls,'--core-library',library,'--core-query','compiled','--lake',args.lake,'--output',path,'--map',mapping]);register(path);register(mapping)
            mapped=json.loads(mapping.read_text());require(mapped['source']==source.name and mapped['mappings'],'actual map is empty or names another source')
            lines=path.read_text().splitlines();source_lines=source.read_text().splitlines()
            for item in mapped['mappings']:
                require(0<item['core_line']<=len(lines) and item['column']>0,'invalid generated origin position')
                if item.get('source',mapped['source'])==source.name:require(0<item['line']<=len(source_lines),'invalid authored origin line')
            treatment=source.parent.name
            expected_sites=[site for site in authored['sites'] if site['treatment']==treatment and site['entry']==entry]
            for site in expected_sites:
                require(any(item.get('source',mapped['source'])==site['source_label'] and item['line']==site['line'] for item in mapped['mappings']),'selected module entry lost worker/root authored origin')
            for decoy in authored['decoy_sites']:
                if decoy['file']==treatment+'/entry.vive':require(not any(item.get('source',mapped['source'])==decoy['source_label'] and item['line']==decoy['line'] for item in mapped['mappings']),'unused root finish decoy appeared as emitted origin')
            report['source_maps'].append(dict(label=label,treatment=treatment,entry=entry,calls=calls,path=str(mapping),expected_sites=expected_sites,observed=mapped));save()
            run(label+'-Core',[tools['vive'],'check',path])
        expected_api=apis
        # Count the exact enumerated commands, including one explicit missing-grant refusal.
        planned=3+2*len(models)+(2+len(entries))*len(clients)+len(cells)*(3*len(entries)+3*len(groups)+len(opts)*(len(pairs)+len(rows)))+1
        require(len(models)==3 and len(groups)==8 and planned==246,'exact three-model/eight-group forecast required')
        limits=['Eight inherited modular compound policy histories repeated across treatments/call modes/optimizations give32Reference/64native observations. Internal vectors/padding are not directly observed.',
            'Pure provider Core is rendered from provider inputs only and checked against ordinary public native provider shapes. It supplies values/faults, not physical event/count evidence.',
            'Exact existing observer performs real tmpfile/fclose callbacks; compare complete frozen events/finalizations/live/raw-word arrays. Legacy selectors3/4 select keep/replace within separate record/named pairs; each acquires exactly two owners.',
            'Only documented compile-time symbol substitutions are used; both exact ABI headers are force-included across every generated/host translation unit. Existing foreign-module trust is denied once then explicitly supplied, never broadened.',
            'Separate Lower.tagName correction repairs ordinary modular Err cleanup before the Check module-scope permission; original control failure and corrected baseline remain distinct. Existing same-policy keep/replace scopes only. Ordinary Err cleanup validates terminal payloads before discard/replace; raw trapped cleanup must remain distinct. No pending/retained/borrowed/concurrency grant, broader profile/cardinality, novel owner ABI, generic native proof, performance/size/token or whole-agent claim.',
            'Project Lean source/artifact and native dependency identities are cooperative provenance, not compiled-freshness or SDK attestation.']
        plan=dict(revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,contract_revision=args.contract_revision,input_blobs=blobs,inputs=identities,frozen_cases=cases,observer=observer,origins=origins,source_transitions=transitions,expected_api=expected_api,
            enumerated_counts=dict(commands=planned,expected_exit0=planned-1,expected_exit1=1,contextual_histories=len(rows),Reference=len(cells)*len(rows),native=len(cells)*len(opts)*len(rows),combined_cells=len(cells),entry_call_cells=len(cells)*len(entries),ELFs=len(cells)*len(opts)*len(pairs)),
            reference_groups=[dict(entry=e,provider_input=inputs,ids=[r['id'] for r in group]) for e,inputs,group in groups],lean_project_roots=roots,lean_sdk_boundaries=sdk,limits=limits)
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');report.update(status='prepared',revision=args.revision,tools_source_declared=args.tools_source,packet_revision=PACKET,contract_revision=args.contract_revision,input_blobs=blobs,inputs=identities,limits=limits);save()
        if not args.execute:code=0;return code
        report['status']='running';save();run('native-provider-Core',[tools['vive'],'check',provider]);before=snapshot('native-provider-before',provider)
        require({row['name'] for row in before.interface['procedures']}=={'open_a','open_b','open_c','open_d','read','finish'},'unexpected ordinary native provider surface');contracts(before.interface)
        for serialized,item in models.items():
            label='model-'+item['key'];run(label+'-Core',[tools['vive'],'check',item['path']]);captured=snapshot(label+'-snapshot',item['path'])
            require(stack.public_shape(captured.interface)==stack.public_shape(before.interface),'pure model changed ordinary provider contracts');contracts(captured.interface)
            report['provider_models'].append(dict(provider_inputs=item['inputs'],provider=str(item['path']),identity=stack.identity(item['path']),snapshot_revision=captured.revision));save()
        for treatment,source in clients.items():
            options=['--core-library',provider,'--core-query','compiled','--lake',args.lake]
            checked=json.loads(run(treatment+'-Source',[ROOT/'surface/vive','check',source,*options]));require(checked['status']=='checked','missing Source admission summary')
            report['apis'][treatment]={}
            for entry in entries:
                literal=apis[entry]
                expected={**literal,'fingerprint':hashlib.sha256(json.dumps(literal,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()}
                api=json.loads(run(treatment+'-'+entry+'-API',[ROOT/'surface/vive','api',source,'--entry',entry,*options]));report['apis'][treatment][entry]=api;save();require(exact(api,expected),'entire frozen selected-entry API differs')
            inspection=json.loads(run(treatment+'-inspect',[tools['surfaceCompiler'],'request'],input_text=json.dumps(dict(operation='inspect',path=str(source),provider=str(provider),providerInterface=before.interface))))['result']
            expected=origins['inspection_expected'];binding=origins['canonical_binding'];require(set(inspection['providers'])==set(expected['provider_keys']) and sorted(inspection['resources'])==expected['resources'],'canonical worker provider/resource identities differ')
            finalizer=inspection['providers'][binding['Source_finalizer']];require(finalizer['callee']==binding['Core_finalizer'] and finalizer['inputs']==[0],'worker finalizer did not bind actual Core finish')
            require({k:inspection['functions'][binding['Root_decoy']][k] for k in expected['decoy']}==expected['decoy'] and binding['Root_decoy'] not in inspection['providers'],'private root finish decoy acquired provider authority')
            scopes=inspection['failure_scope_report'];require(all(scopes[k]==expected[k] for k in ['module_scope','loop_scope','ownership_checked']),'actual modular Source profile not admitted')
            for entry in entries:
                failure_rows=[item for item in scopes['failures'] if item['function']=='worker.'+entry and [d['name'] for d in item['cleanup']]==['b','a']]
                require(failure_rows and all(all(d['type']=='worker.Lease' and d['policy']==('keep' if entry.endswith('_keep') else 'replace') for d in item['cleanup']) for item in failure_rows),'ordered canonical worker cleanup duties missing')
            report.setdefault('linked_inspections',{})[treatment]=inspection;save()
        denied=False
        for treatment,calls in cells:
            source=clients[treatment]
            label=treatment+'-'+calls;directory=out/'native'/treatment/calls;directory.mkdir(parents=True)
            for entry in entries:emit(label+'-'+entry,source,provider,entry,calls,directory/(entry+'.vive'))
            exports=directory/'exports';generated={}
            # Each emitted module owns private variants. Admit and export it
            # independently; never merge or rewrite compiler-generated types.
            for entry in entries:
                symbol=observer['exports'][entry]['c_symbol'];destination=exports/entry
                arguments=[tools['nativeC'],'export-many',directory/(entry+'.vive'),destination,observer['exports'][entry]['core_export'],symbol]
                if not denied:
                    refusal=[*arguments];refusal[3]=directory/'refused-exports';run('missing-existing-foreign-grant',refusal,expected=1)
                    diagnostic=report['commands'][-1]['stdout']+'\n'+report['commands'][-1]['stderr']
                    require('requires host trust for declaring module' in diagnostic and str(provider) in diagnostic and 'vstack408_' in diagnostic,'wrong missing-grant refusal');denied=True
                run(label+'-'+entry+'-native-export',[*arguments,'--trust-foreign-module',provider])
                path=destination/(symbol+'.c');generated[entry]=path
                require(re.search(r'bool\s+'+re.escape(symbol)+r'\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){2}(?:uint64_t\s*\*\s*\w+\s*,\s*)uint64_t\s*\*\s*\w+\s*\)\s*\{',path.read_text()),'actual two-input/two-output C definition differs')
            for path in exports.rglob('*'):
                if path.is_file():register(path)
            report['native_exports'].append(dict(treatment=treatment,calls=calls,independent_modules=[str(directory/(entry+'.vive')) for entry in entries],files={str(path.relative_to(out)):stack.identity(path) for path in directory.rglob('*') if path.is_file()}));save()
            for entry,serialized,group in groups:
                item=models[serialized];work=out/'reference'/treatment/calls/entry/item['key'];work.mkdir(parents=True)
                path=work/'program.vive';emit(label+'-'+entry+'-'+item['key'],source,item['path'],entry,calls,path)
                output=run(label+'-'+entry+'-'+item['key']+'-Reference',[args.lake,'env','lean','--run',stack.REFERENCE,path,observer['exports'][entry]['core_export'],*[','.join(map(str,row['inputs'])) for row in group]])
                actuals=[json.loads(line) for line in output.splitlines()];require(len(actuals)==len(group),'incomplete Reference batch')
                for literal,actual in zip(group,actuals):
                    report['reference'].append(dict(treatment=treatment,calls=calls,id=literal['id'],observed=actual));save();require(exact(actual,literal['reference']),'whole frozen Reference value/refusal/fault tuple differs')
            for opt in opts:
                for shape,pair in pairs.items():
                    binary=directory/(shape+'-native-O'+opt);owned.append(binary)
                    run(label+'-'+shape+'-cc-O'+opt,[args.cc,'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',ROOT/'core/runtime',*['-D'+value for value in pair['compile_defines']],*itertools.chain.from_iterable(('-include',header) for header in headers),*[generated[entry] for entry in pair['entries']],host,'-o',binary]);register(binary)
                    for literal in rows:
                        if literal['shape']!=shape:continue
                        report['active_native']=dict(shape=shape,treatment=treatment,calls=calls,opt=opt,id=literal['id']);save()
                        actual=json.loads(run(label+'-O'+opt+'-'+literal['id'],[binary,literal['observer_selector'],*literal['inputs'],*model.native_args(literal['provider'])]))
                        report['native'].append(dict(shape=shape,treatment=treatment,calls=calls,opt=opt,id=literal['id'],observed=actual));save();require(exact(actual,literal['native']),'whole native words/events/finalizations/live/sentinels differ')
        require(len(report['source_maps'])==len(cells)*(len(entries)+len(groups)),'incomplete actual source-map matrix')
        after=snapshot('native-provider-after',provider);require(exact(before.interface,after.interface) and before.revision==after.revision,'provider changed during execution')
        require(len(report['commands'])==planned and sum(row['exit']==0 for row in report['commands'])==planned-1 and sum(row['exit']==1 for row in report['commands'])==1,'actual command stream differs from enumerated loops')
        require((len(report['reference']),len(report['native']),len(owned))==(len(cells)*len(rows),len(cells)*len(opts)*len(rows),len(cells)*len(opts)*len(pairs)),'incomplete observation/ELF matrix');guard()
        report.update(status='passed',active_native=None,counts=dict(commands=len(report['commands']),exit0=planned-1,expected_exit1=1,Reference=len(report['reference']),native=len(report['native']),ELFs=len(owned),maps=len(report['source_maps']),provider_configs=len(models),contextual_histories=len(rows)));code=0
    except (Exception,KeyboardInterrupt) as error:report.update(status='failed',failure=str(error),failure_type=type(error).__name__)
    finally:
        if report['status']=='passed':
            try:
                for path in owned:
                    require(path.is_file() and path.resolve().is_relative_to(out) and not path.is_symlink(),'owned ELF boundary changed');report['retired'].append(dict(path=str(path),**stack.identity(path)));path.unlink()
                report['retired_absent']=all(not path.exists() for path in owned);require(report['retired_absent'],'owned ELF remains')
            except Exception as error:report.update(status='failed',retirement_failure=str(error));code=1
        elif owned:report['retained_outputs']=[str(path) for path in owned if path.exists()]
        save();(out/'actual.exit').write_text(str(code)+'\n');(out/'summary.json').write_text(json.dumps(dict(status=report['status'],actual_exit=code,counts=report.get('counts'),retired_absent=report.get('retired_absent')),indent=2)+'\n')
        print(json.dumps({key:report.get(key) for key in ['status','failure','counts']}))
    return code


if __name__=='__main__':raise SystemExit(main())
