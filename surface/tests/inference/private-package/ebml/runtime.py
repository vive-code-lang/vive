"""Matched EBML private-header lanes: eight frozen histories,24/48 observations.

Explicit and declared-default controls remain distinct from the untouched
production type-hole candidate. Each lane requires actual Core/package checks.
"""
import argparse
import ctypes as C
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
PACKET='1b3946f3613427f4fde4b39c1674d8b891965850'
PARENT=HERE.parent/'runtime.py'
_spec=importlib.util.spec_from_file_location('ebml_private_runtime_helpers',PARENT)
p=importlib.util.module_from_spec(_spec);sys.modules[_spec.name]=p;_spec.loader.exec_module(p)
a,b,require=p.a,p.b,p.require
NAMES=[('ebml_width_status','status'),('ebml_width_marker','marker'),('ebml_width_width','width')]


def expected(row,field):
    return int(row['expected']['ok']) if field=='status' else row['expected'][field]


def validate_sources(here):
    """Preserve the original annotation/default-only lane controls."""
    header=b'private fn ebml_width(byte, maximum, edit marker, edit width)'
    explicit=b'private fn ebml_width(byte:word, maximum:word, edit marker:word, edit width:word)'
    hole=(here/'type-holes.vive').read_bytes()
    require(hole.count(header)==1 and hole.replace(header,explicit,1)==(here/'explicit.vive').read_bytes(),
            'private annotation-only relation differs')
    body=b'  guard maximum in 1..9, 0 < byte\n'
    require(all((here/(lane+'.vive')).read_bytes().count(body)==1 for lane in ('explicit','default','type-holes')),'body anchor differs')
    require(len({(here/(lane+'.vive')).read_bytes().split(body,1)[1] for lane in ('explicit','default','type-holes')})==1,
            'lane body/exit/caller bytes differ')


def main(*, here=HERE, packet=PACKET, source_validation=validate_sources,
         extra_inputs=(), extra_frozen=(), execute_default=True, description=None,
         scope=None, limits=None):
    HERE, PACKET = Path(here).resolve(), packet
    parser=argparse.ArgumentParser(description=description or __doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--tools-source',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--package-core',type=Path,required=True)
    parser.add_argument('--cc',default='/usr/bin/cc')
    parser.add_argument('--lane',choices=('explicit','default','type-holes'),default='explicit')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--execute',dest='execute',action='store_true')
    mode.add_argument('--prepare-only',dest='execute',action='store_false')
    parser.set_defaults(execute=execute_default)
    args=parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out=args.output.resolve()
    require(out!=Path('/tmp') and out.is_relative_to(Path('/tmp')),'new /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report=dict(status='preparing',lane=args.lane,commands=[],reference=[],native=[],retired=[])
    owned,code=[],1
    def save():(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    def git(*argv):return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)
    try:
        require(all(re.fullmatch('[0-9a-fA-F]{40}',v) for v in (args.revision,args.tools_source)),'full producing/tools commits required')
        revision=git('rev-parse','HEAD').decode().strip()
        require(revision==args.revision.lower(),'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip()==b'commit','available tools-source commit required')
        require(args.lake.is_absolute() and args.lake.is_file() and args.tools.is_absolute(),'absolute prebuilt tools required')
        require(args.package_core.is_absolute() and args.package_core.is_file() and os.access(args.package_core,os.X_OK),'absolute prebuilt packageCore required')
        cc=shutil.which(args.cc);require(cc,'system C compiler required')
        tools=dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                   lean=args.lake.parent/'lean',packageCore=args.package_core,cc=Path(cc))
        tool_stats={n:(path.stat().st_dev,path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns) for n,path in tools.items()}
        reader=ROOT/'surface/tests/host-ordering/HostReference.lean'
        frozen=[HERE/name for name in dict.fromkeys(('CASES.json','ORIGINS.json','explicit.vive','default.vive','type-holes.vive','vive.toml',*extra_frozen))]
        files=[Path(__file__).resolve(),PARENT,p.HELPER,ROOT/'surface/tests/logical-signatures/baseline.py',reader,ROOT/'vive',
               *frozen,*extra_inputs,*sorted((ROOT/'core/tools/packages').glob('*.py')),
               *sorted((ROOT/'core/runtime').rglob('*.h'))]
        blobs={}
        for path in files:
            name=path.relative_to(ROOT).as_posix()
            require(path.read_bytes()==git('show',revision+':'+name),'selected input differs from Git: '+name)
            blobs[name]=git('rev-parse',revision+':'+name).decode().strip()
        for path in frozen:
            require(path.read_bytes()==git('show',PACKET+':'+path.relative_to(ROOT).as_posix()),'frozen packet changed: '+path.name)
        source_validation(HERE)
        source=HERE/(args.lane+'.vive')
        program=out/'program.vive';program.write_bytes(source.read_bytes())
        package=out/'package';package.mkdir()
        selected=package/source.name;selected.write_bytes(source.read_bytes())
        manifest=(HERE/'vive.toml').read_text()
        require(manifest.count('"explicit.vive"')==1,'frozen package source selection differs')
        manifest_path=package/'vive.toml';manifest_path.write_text(manifest.replace('"explicit.vive"',json.dumps(source.name),1))
        case_packet=json.loads((HERE/'CASES.json').read_text())
        require(case_packet['input_order']==['byte','maximum','marker_seed','width_seed'],'frozen input order differs')
        rows=case_packet['cases']
        require(len(rows)==len({r['id'] for r in rows})==8,'eight unique histories required')
        for row in rows:
            require(len(row['inputs'])==4 and all(type(v) is int and 0<=v<=b.MAX_WORD for v in row['inputs']),'four exact word inputs required')
            require(type(row['expected']['ok']) is bool and all(type(row['expected'][f]) is int and 0<=row['expected'][f]<=b.MAX_WORD
                    for f in ('marker','width')),'literal complete-word expectations required')
            require(all(expected(row,f)!=b.INITIAL for _,f in NAMES),'output sentinel collides')
        observations=[(row,name,field) for row in rows for name,field in NAMES]
        tape=out/'inputs.json';tape.write_text(json.dumps([dict(id=row['id']+'/'+name,procedure=name,
            inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row,name,_ in observations])+'\n')
        generated=out/'generated';cache=out/'package-cache'
        check=[tools['vive'],'check',program]
        package_check=[ROOT/'vive','package','check',package,'--cache',cache]
        reference=[args.lake,'env','lean','--run',reader,program,tape]
        export=[tools['nativeC'],'export-many',program,generated,*[v for name,_ in NAMES for v in (name,'vive_'+name)]]
        compiles=[]
        for opt in ('0','2'):
            path=out/('ebml-'+args.lane+'-O'+opt+'.so');owned.append(path)
            compiles.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                *[generated/('vive_'+name+'.c') for name,_ in NAMES],'-o',path])
        plan=dict(revision=revision,tools_source_declared=args.tools_source,packet_revision=PACKET,lane=args.lane,
            expected_counts=dict(histories=8,reference=24,native=48,commands=6),accessors=NAMES,oracles=rows,
            check=list(map(str,check)),package_check=list(map(str,package_check)),reference=list(map(str,reference)),
            export=list(map(str,export)),compile=[list(map(str,c)) for c in compiles],
            source=dict(original=str(source),program_sha256=hashlib.sha256(program.read_bytes()).hexdigest(),
                        package_source=str(selected),manifest=manifest_path.read_text()),
            scope='Same eight literal histories across explicit/default/type-hole Source lanes;24 Reference/48 nativeO0/O2 accessor observations per successful lane. Default is declared places:word cost control, not inference. No source substitution or legacy adapter.',
            limits='Actual Core and separate package admission required. Type-hole production inference is pending until a compatible prebuilt tool admits the untouched file. No runtime-only inference proof, host input-memory, binary-size, >2x, cost, generic resource or native theorem claim.')
        if scope is not None:plan['scope']=scope
        if limits is not None:plan['limits']=limits
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        watched={path:(path.stat().st_dev,path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns) for path in files+[program,selected,manifest_path,tape]}
        report.update(status='running',revision=revision,packet_revision=PACKET,input_blobs=blobs,scope=plan['scope'],limits=plan['limits'],
            tools_source_declared=args.tools_source,tools={n:dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()) for n,path in tools.items()},
            source=plan['source'],build='Prebuilt tools and selected Git/input/tool stat guards; no compiler build or fresh SDK attestation.')
        env=dict(os.environ,VIVE_PACKAGE_CORE=str(args.package_core),PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        save()
        def guard():
            require(git('rev-parse','HEAD').decode().strip()==revision,'HEAD changed')
            require(all((path.stat().st_dev,path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns)==tool_stats[n] for n,path in tools.items()),'tool changed')
            require(all((path.stat().st_dev,path.stat().st_ino,path.stat().st_size,path.stat().st_mtime_ns)==v for path,v in watched.items()),'selected input changed')
        def run(label,argv):
            guard();command=list(map(str,argv));started=time.monotonic()
            with subprocess.Popen(command,cwd=ROOT/'core',env=env,stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,text=True,start_new_session=True) as child:
                timed_out=interrupted=False
                try:stdout,stderr=child.communicate(timeout=600)
                except (subprocess.TimeoutExpired,KeyboardInterrupt) as error:
                    timed_out=isinstance(error,subprocess.TimeoutExpired)
                    interrupted=isinstance(error,KeyboardInterrupt)
                    try:os.killpg(child.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    stdout,stderr=child.communicate()
                row=dict(label=label,argv=command,expected=0,exit=child.returncode,
                    stdout=stdout,stderr=stderr,seconds=time.monotonic()-started,
                    timed_out=timed_out,interrupted=interrupted)
            report['commands'].append(row)
            (out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr);save()
            if interrupted:raise KeyboardInterrupt
            if timed_out:
                report['child_timeout']=True;save()
                raise subprocess.TimeoutExpired(command,600,stdout,stderr)
            require(row['exit']==0,label+': unexpected exit '+str(row['exit']));guard();return stdout
        if not args.execute:
            report.update(status='prepared',execution='No targets run; pass --execute to qualify this lane.')
            code=0;save();print(json.dumps(dict(status='prepared',lane=args.lane,commands=0)))
            return code
        run('Core-admission',check)
        report['package_observation']=json.loads(run('package-admission',package_check));save()
        observed=json.loads(run('Reference',reference));require(len(observed)==24,'Reference count differs')
        for actual,(row,name,field) in zip(observed,observations):
            report['reference'].append(dict(id=row['id'],accessor=name,observed=actual));save()
            require((actual['id'],actual['ok'],actual['words'],actual['fault'])==(row['id']+'/'+name,True,[expected(row,field)],None),'Reference literal differs')
            require((actual['allocations'],actual['owners_created'],actual['owners_released'],actual['elements_held'],actual['byte_regions'])==(0,0,[],0,[]),'unexpected Reference effects')
        run('native-export-three',export)
        report['prototypes']={name:a.word_prototype(generated/('vive_'+name+'.c'),'vive_'+name,4) for name,_ in NAMES};save()
        for opt,command,path in zip(('0','2'),compiles,owned):
            run('native-cc-O'+opt,command);library=C.CDLL(str(path))
            functions={name:getattr(library,'vive_'+name) for name,_ in NAMES}
            for name,_ in NAMES:functions[name].argtypes=[b.WORD]*4+[C.POINTER(b.WORD)];functions[name].restype=C.c_bool
            for row,name,field in observations:
                report['active_native']=dict(opt=opt,id=row['id'],accessor=name);save()
                output=(b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                ok=bool(functions[name](*row['inputs'],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                report['native'].append(dict(opt=opt,id=row['id'],accessor=name,ok=ok,word=int(output[1]),
                    output_guards=[int(output[0]),int(output[2])],input_unchanged=None));save()
                require(ok and output[1]==expected(row,field),'native literal differs: '+row['id']+'/'+name)
                require((output[0],output[2])==(b.BEFORE,b.AFTER),'native output guards differ')
            del functions,library
        report['active_native']=None;guard()
        require((len(report['commands']),len(report['reference']),len(report['native']))==(6,24,48),'incomplete lane')
        if cache.exists():
            require(cache.parent==out and not cache.is_symlink(),'cache ownership differs')
            files_owned=[path for path in cache.rglob('*') if path.is_file()]
            report['retired'].append(dict(path=str(cache),kind='owned package admission cache',bytes=sum(p.stat().st_size for p in files_owned),
                allocated=sum(p.stat().st_blocks*512 for p in files_owned)))
            shutil.rmtree(cache)
        report.update(status='passed',counts=dict(histories=8,reference=24,native=48,commands=6));code=0
    except KeyboardInterrupt:report.update(status='interrupted',failure='KeyboardInterrupt',child_interrupted=True);code=130
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout') or report.get('child_interrupted'):
            report['retained_after_interruption']=[str(path) for path in owned if path.exists()]
        else:
            for path in owned:
                if path.is_file():
                    info=path.stat();report['retired'].append(dict(path=str(path),bytes=info.st_size,allocated=info.st_blocks*512,sha256=hashlib.sha256(path.read_bytes()).hexdigest()));path.unlink()
        if report.get('status')!='passed' and (out/'package-cache').exists():
            report['retained_package_cache']=str(out/'package-cache')
        report['retired_elf_paths_absent']=all(not path.exists() for path in owned) if report.get('status')=='passed' else None
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}));return code


if __name__=='__main__':raise SystemExit(main())
