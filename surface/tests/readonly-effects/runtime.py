"""Frozen readonly effects:12 admission cases;18 input histories,48/96 observations."""
import argparse
import ctypes as C
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PACKET = 'dbf0b3666'
# Physical argument/fresh-result counts and ordinary-ERR occupancy from frozen Source.
SCHEMAS = {'R03':(1,2,False),'R04':(1,2,False),'R05':(1,1,False),
           'R08':(2,1,True),'R09':(1,2,False),'R10':(1,2,False)}
HELPER = ROOT/'surface/tests/logical-signatures/assignments/baseline.py'
spec = importlib.util.spec_from_file_location('readonly_word_helpers',HELPER)
a = importlib.util.module_from_spec(spec);sys.modules[spec.name] = a
spec.loader.exec_module(a)
b = a.b;sys.modules[b.__name__] = b
require = b.require


def observer(case_id,arity,width,err_words):
    """Only structural callers: no literal expected values enter this source."""
    outputs = ['v'+str(i) for i in range(width)]
    inputs = ['x'+str(i) for i in range(arity)]
    pieces,roots = [],[]
    for field in [None,*range(width)]:
        name = 'readonly_'+case_id.lower()+('_status' if field is None else '_word'+str(field))
        roots.append((name,field))
        lines = ['proc '+name+' in '+' '.join('val '+x+':word' for x in inputs)+
                 ' result?:word ok = result err =',
                 '  locals '+' '.join(x+':word' for x in outputs),
                 '  call probe '+' '.join(inputs+outputs)+' -> accepted refused',
                 'accepted:','  set result '+('1' if field is None else outputs[field])]
        lines += ['  drop '+x for x in outputs]+['  return ok','refused:']
        if err_words or field is None:
            lines += ['  set result '+('0' if field is None else outputs[field])]
            if err_words:lines += ['  drop '+x for x in outputs]
            lines += ['  return ok']
        else:
            # Fresh results are vacant on this exit; never read or drop them.
            lines += ['  return err']
        pieces.append('\n'.join(lines+['end','']))
    return '\n'.join(pieces),roots


def expected(row,field):
    return int(row['expected']['ok']) if field is None else row['expected']['words'][field]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--tools-source',required=True,help='full declared prebuilt-tool source commit')
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--cc',default='cc')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out != Path('/tmp') and out.is_relative_to(Path('/tmp')),'new /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',commands=[],admission=[],violations=[],reference=[],native=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        require(all(re.fullmatch(r'[0-9a-fA-F]{40}',v) for v in (args.revision,args.tools_source)),
                'full revision/tools-source commit required')
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == args.revision.lower(),'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip() == b'commit','available tools-source commit required')
        packet = git('rev-parse',PACKET).decode().strip()
        cases = json.loads(git('show',packet+':surface/tests/readonly-effects/CASES.json'))['cases']
        decisions = json.loads(git('show',packet+':surface/tests/readonly-effects/DECISIONS.json'))
        overlay = {d['id']:d['expect'] for d in decisions['cases']}
        require(overlay == {'Q11':'refuse','Q12':'refuse'},'frozen readonly decision differs')
        require(len(cases) == len({c['id'] for c in cases}) == 12,'12 distinct semantic cases required')
        for c in cases:
            c['expect'] = overlay.get(c['id'],c['expect'])
            require(c['expect'] in ('admit','refuse') and Path(c['source']).name == c['source'],'invalid frozen case')
        require({c['id'] for c in cases if c['expect']=='admit'} == set(SCHEMAS),'positive profiles differ')
        require(args.lake.is_absolute() and args.lake.is_file() and args.tools.is_absolute(),'absolute prebuilt tools required')
        cc = shutil.which(args.cc);require(cc,'C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        stats = {n:(p.stat().st_size,p.stat().st_mtime_ns) for n,p in tools.items()}
        reader = ROOT/'surface/tests/host-ordering/HostReference.lean'
        frozen = [HERE/'CASES.json',HERE/'DECISIONS.json']+[HERE/'sources'/c['source'] for c in cases]
        files = frozen+[HERE/'runtime.py',HELPER,HELPER.parent.parent/'baseline.py',reader]
        blobs = {}
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+relative),'selected input differs from Git: '+relative)
            if path in frozen:require(path.read_bytes() == git('show',packet+':'+relative),'frozen input changed')
            blobs[relative] = git('rev-parse',revision+':'+relative).decode().strip()
        input_stats = {p:(p.stat().st_size,p.stat().st_mtime_ns) for p in files}
        studies = []
        for c in cases:
            if c['expect'] != 'admit':continue
            arity,width,err_words = SCHEMAS[c['id']];rows = c['rows']
            require(len(rows)==3 and len({r['id'] for r in rows})==3,'three literal rows per Source family required')
            for row in rows:
                e = row['expected']
                require(len(row['inputs'])==arity and len(e['words'])==width and type(e['ok']) is bool,'frozen shape differs')
                require(all(type(v) is int and 0<=v<=b.MAX_WORD for v in row['inputs']+e['words']),'exact full words required')
                require(err_words or e['ok'],'unexpected inner-ERR oracle outside R08')
                require(all(expected(row,f)!=b.INITIAL for f in [None,*range(width)]),'output sentinel collides')
            work = out/c['id'];work.mkdir()
            text,roots = observer(c['id'],arity,width,err_words)
            (work/'observers.vive').write_text(text)
            program = work/'program.vive'
            program.write_bytes(git('show',packet+':'+(HERE/'sources'/c['source']).relative_to(ROOT).as_posix())+b'\n'+text.encode())
            tape = work/'inputs.json'
            tape.write_text(json.dumps([dict(id=c['id']+'/'+row['id']+'/'+name,procedure=name,
                inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row in rows for name,_ in roots])+'\n')
            generated = work/'generated';paths=[];compile_commands=[]
            for opt in ('0','2'):
                path = work/('observers-O'+opt+'.so');owned.append(path);paths.append(path)
                compile_commands.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                    *[generated/('vive_'+name+'.c') for name,_ in roots],'-o',path])
            studies.append(dict(case=c,arity=arity,width=width,ERR_words=err_words,roots=roots,program=program,
                generated=generated,paths=paths,check=[tools['vive'],'check',program],
                reference=[args.lake,'env','lean','--run',reader,program,tape],
                export=[tools['nativeC'],'export-many',program,generated,*[v for n,_ in roots for v in (n,'vive_'+n)]],
                compile=compile_commands,observer_source=text,program_sha256=hashlib.sha256(program.read_bytes()).hexdigest()))
        plan = dict(revision=revision,packet_revision=packet,decisions=decisions,schemas=SCHEMAS,
            expected_counts=dict(source_admission=12,histories=18,reference=48,native=96),
            studies=[dict(case=s['case'],arity=s['arity'],width=s['width'],ERR_words=s['ERR_words'],roots=s['roots'],
                observer_source=s['observer_source'],program_sha256=s['program_sha256'],check=list(map(str,s['check'])),
                reference=list(map(str,s['reference'])),export=list(map(str,s['export'])),
                compile=[list(map(str,cmd)) for cmd in s['compile']]) for s in studies])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,packet_revision=packet,tools_source_declared=args.tools_source,
            scope='12 frozen semantic decisions; six admitted Source families x3 rows=18 Source/input histories. Reused0/HIGH/MAX stimuli and accessor/O0/O2 repetitions are not new blind histories. Scalar arguments by value; no host input-memory, package, native theorem, numeric default or task-cost claim.',
            input_blobs=blobs,inputs={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
            tools={n:dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for n,p in tools.items()},
            build='Prebuilt tools and selected input/tool stat guards; no fresh SDK/build attestation.')

        def guard():
            require(git('rev-parse','HEAD').decode().strip()==revision,'HEAD changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns)==stats[n] for n,p in tools.items()),'tool changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns)==v for p,v in input_stats.items()),'input changed')

        def run(label,argv,expected_exit=0,enforce=True):
            guard();command=list(map(str,argv))
            try:result=subprocess.run(command,cwd=ROOT/'core',capture_output=True,text=True,timeout=600)
            except subprocess.TimeoutExpired as error:
                decode=lambda v:v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['commands'].append(dict(label=label,argv=command,expected=expected_exit,exit=None,status='timeout',stdout=decode(error.stdout),stderr=decode(error.stderr)))
                report['child_timeout']=True;save();raise
            receipt=dict(label=label,argv=command,expected=expected_exit,exit=result.returncode,stdout=result.stdout,stderr=result.stderr)
            report['commands'].append(receipt);save();guard()
            if enforce:require(result.returncode==expected_exit,label+': unexpected exit '+str(result.returncode))
            return receipt

        for c in cases:
            expected_exit=0 if c['expect']=='admit' else 1
            actual=run(c['id']+'-Source',[tools['vive'],'check',HERE/'sources'/c['source']],expected_exit,False)
            diagnostic=('assignment requires an edit parameter' if c['id']=='R01' else 'requires edit')
            valid=actual['exit']==expected_exit and (expected_exit==0 or diagnostic in actual['stdout']+actual['stderr'])
            report['admission'].append(dict(id=c['id'],expect=c['expect'],actual_exit=actual['exit'],diagnostic_matches=valid))
            if not valid:report['violations'].append(c['id']+': admission/effect diagnostic differs')
            save()
        require(not report['violations'],'semantic admission controls failed; no positive runtime attempted')
        for s in studies:
            c=s['case'];cid=c['id'];run(cid+'-Core-observers',s['check'])
            observations=[(row,name,field) for row in c['rows'] for name,field in s['roots']]
            observed=json.loads(run(cid+'-Reference',s['reference'])['stdout'])
            require(len(observed)==len(observations),'Reference count differs')
            for o,(row,name,field) in zip(observed,observations):
                report['reference'].append(dict(case=cid,id=row['id'],accessor=name,observed=o));save()
                require((o['id'],o['ok'],o['words'],o['fault'])==(cid+'/'+row['id']+'/'+name,True,[expected(row,field)],None),'Reference literal/inner exit differs')
                require((o['allocations'],o['owners_created'],o['owners_released'],o['elements_held'],o['byte_regions'])==(0,0,[],0,[]),'unexpected Reference effect')
            run(cid+'-export-scalars',s['export'])
            s['prototypes']={name:a.word_prototype(s['generated']/('vive_'+name+'.c'),'vive_'+name,s['arity']) for name,_ in s['roots']}
            report.setdefault('prototypes',{})[cid]=s['prototypes'];save()
            for opt,command,path in zip(('0','2'),s['compile'],s['paths']):
                run(cid+'-cc-O'+opt,command);library=C.CDLL(str(path))
                functions={name:getattr(library,'vive_'+name) for name,_ in s['roots']}
                for name,_ in s['roots']:
                    functions[name].argtypes=[b.WORD]*s['arity']+[C.POINTER(b.WORD)];functions[name].restype=C.c_bool
                for row,name,field in observations:
                    report['active_native']=dict(case=cid,opt=opt,id=row['id'],accessor=name);save()
                    output=(b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                    ok=bool(functions[name](*row['inputs'],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                    report['native'].append(dict(case=cid,opt=opt,id=row['id'],accessor=name,ok=ok,word=int(output[1]),output_guards=[int(output[0]),int(output[2])],input_unchanged=None));save()
                    require(ok and output[1]==expected(row,field),'native literal/inner exit differs')
                    require((output[0],output[2])==(b.BEFORE,b.AFTER),'native output guard differs')
                del functions,library
        report['active_native']=None;guard()
        require((len(report['reference']),len(report['native']))==(48,96),'incomplete runtime matrix')
        report.update(status='passed',counts=dict(admission=12,histories=18,reference=48,native=96));code=0
    except KeyboardInterrupt:
        report.update(status='interrupted',failure='KeyboardInterrupt',child_interrupted=True);code=130
    except Exception as error:report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout') or report.get('child_interrupted'):
            report['retained_after_interruption']=[str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    info=path.stat();report['retired'].append(dict(path=str(path),bytes=info.st_size,allocated=info.st_blocks*512));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts','violations')}));return code


if __name__ == '__main__':
    raise SystemExit(main())
