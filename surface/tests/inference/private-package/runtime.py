"""Frozen private tree_words control: six histories, 12/24 observations.

Optional materialized input must equal the explicit Git control byte-for-byte.
Inference and package admission are separate gates, not performed here.
"""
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
ROOT = HERE.parents[3]
PACKET = 'dfc5c73ecec674e2190aa5bcff8462a9673b491b'
HELPER = ROOT/'surface/tests/logical-signatures/assignments/baseline.py'
spec = importlib.util.spec_from_file_location('private_type_word_helpers',HELPER)
a = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = a
spec.loader.exec_module(a)
b = a.b
sys.modules[b.__name__] = b
require = b.require


def expected(row,field):
    return int(row['expected']['ok']) if field == 'status' else row['expected']['words']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True,help='full producing HEAD commit')
    parser.add_argument('--tools-source',required=True,help='full declared prebuilt-tool source commit')
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--source',type=Path,help='absolute /tmp materialized product; must equal frozen explicit source')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out != Path('/tmp') and out.is_relative_to(Path('/tmp')),'output must be a new /tmp child')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',commands=[],reference=[],native=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        require(all(re.fullmatch(r'[0-9a-fA-F]{40}',value) for value in
                    (args.revision,args.tools_source)),'full revision and tools-source commits required')
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == args.revision.lower(),'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip() == b'commit','tools source must be an available commit')
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute prebuilt Lake required')
        require(args.tools.is_absolute(),'absolute prebuilt tool directory required')
        cc = shutil.which(args.cc)
        require(cc,'C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        tool_stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        reader = ROOT/'surface/tests/host-ordering/HostReference.lean'
        files = [HERE/'runtime.py',HERE/'CASES.json',HERE/'explicit.vive',HERE/'ORIGINS.json',
                 HELPER,HERE.parents[1]/'logical-signatures/baseline.py',reader]
        blobs = {}
        for path in files:
            name = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+name),'selected input differs from Git: '+name)
            blobs[name] = git('rev-parse',revision+':'+name).decode().strip()
        for path in (HERE/'CASES.json',HERE/'explicit.vive',HERE/'ORIGINS.json'):
            require(path.read_bytes() == git('show',PACKET+':'+path.relative_to(ROOT).as_posix()),'frozen packet changed')
        source = HERE/'explicit.vive'
        if args.source:
            require(args.source.is_absolute() and not args.source.is_symlink(),'absolute regular /tmp product required')
            source = args.source.resolve()
            require(source.is_relative_to(Path('/tmp')) and source.is_file(),'product must be a regular /tmp file')
        source_bytes = source.read_bytes()
        require(source_bytes == git('show',PACKET+':'+(HERE/'explicit.vive').relative_to(ROOT).as_posix()),'product differs from frozen explicit source')
        program = out/'program.vive'
        program.write_bytes(source_bytes)
        watched = {path:(path.stat().st_size,path.stat().st_mtime_ns) for path in set(files+[source,program])}
        rows = json.loads(git('show',PACKET+':'+(HERE/'CASES.json').relative_to(ROOT).as_posix()))['cases']
        require(len(rows) == len({row['id'] for row in rows}) == 6,'six unique frozen histories required')
        for row in rows:
            require(len(row['inputs']) == 2 and row['inputs'][1] == 0 and all(type(v) is int and
                    0 <= v <= b.MAX_WORD for v in row['inputs']),'exact cap/initial0 inputs required')
            require(type(row['expected']['ok']) is bool and type(row['expected']['words']) is int and
                    0 <= row['expected']['words'] <= b.MAX_WORD,'exact literal status/full-word oracle required')
            require(all(expected(row,f) != b.INITIAL for f in ('status','value')),'output sentinel collides with oracle')
        names = [('tree_words_status','status'),('tree_words_value','value')]
        observations = [(row,name,field) for row in rows for name,field in names]
        tape = out/'inputs.json'
        tape.write_text(json.dumps([dict(id=row['id']+'/'+name,procedure=name,
            inputs=[dict(kind='word',value=row['inputs'][0])]) for row,name,_ in observations])+'\n')
        generated = out/'generated'
        check = [tools['vive'],'check',program]
        reference = [args.lake,'env','lean','--run',reader,program,tape]
        export = [tools['nativeC'],'export-many',program,generated,
                  *[v for name,_ in names for v in (name,'vive_'+name)]]
        compile_commands = []
        for opt in ('0','2'):
            path = out/('tree-words-O'+opt+'.so');owned.append(path)
            compile_commands.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                                     *[generated/('vive_'+name+'.c') for name,_ in names],'-o',path])
        association = dict(kind='materialized-byte-identical-product' if args.source else 'explicit-control',
            supplied_path=str(source),retained_program=str(program),sha256=hashlib.sha256(program.read_bytes()).hexdigest(),
            packet_revision=PACKET,explicit_blob=blobs[(HERE/'explicit.vive').relative_to(ROOT).as_posix()],
            scope='Caller-supplied association only; byte identity is not proof of an inference adapter.')
        plan = dict(revision=revision,tools_source_declared=args.tools_source,source=association,
            histories=6,expected_counts=dict(reference=12,native=24),accessors=names,
            check=list(map(str,check)),reference=list(map(str,reference)),export=list(map(str,export)),
            compile=[list(map(str,cmd)) for cmd in compile_commands],
            scope='Six literal histories repeat through status/value and O0/O2. Outer roots always OK; cap by value, initial words0 internal. No input-memory, package, inference, whole-agent or native-proof claim.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=plan['scope'],source=association,inference_executed=False,
            tools_source_declared=args.tools_source,input_blobs=blobs,
            inputs={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
            tools={name:dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                size=tool_stats[name][0],mtime_ns=tool_stats[name][1]) for name,p in tools.items()},
            build='Prebuilt tools; selected Git/input/tool stat guards, not fresh SDK/build attestation.')

        def guard():
            require(git('rev-parse','HEAD').decode().strip() == revision,'HEAD changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns) == tool_stats[n] for n,p in tools.items()),'tool changed')
            require(all((p.stat().st_size,p.stat().st_mtime_ns) == value for p,value in watched.items()),'selected input changed')

        def run(label,argv):
            guard();command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=ROOT/'core',capture_output=True,text=True,timeout=600)
            except subprocess.TimeoutExpired as error:
                decode = lambda v:v.decode(errors='replace') if isinstance(v,bytes) else v or ''
                report['commands'].append(dict(label=label,argv=command,expected=0,exit=None,status='timeout',
                    stdout=decode(error.stdout),stderr=decode(error.stderr)))
                report['child_timeout'] = True;save();raise
            report['commands'].append(dict(label=label,argv=command,expected=0,exit=result.returncode,
                stdout=result.stdout,stderr=result.stderr));save()
            require(result.returncode == 0,label+': unexpected exit '+str(result.returncode));guard()
            return result.stdout

        run('Core-admission',check)
        observed_rows = json.loads(run('Reference',reference))
        require(len(observed_rows) == 12,'Reference count differs')
        for observed,(row,name,field) in zip(observed_rows,observations):
            report['reference'].append(dict(id=row['id'],accessor=name,observed=observed));save()
            require((observed['id'],observed['ok'],observed['words'],observed['fault']) ==
                    (row['id']+'/'+name,True,[expected(row,field)],None),'Reference literal differs')
            require((observed['allocations'],observed['owners_created'],observed['owners_released'],
                    observed['elements_held'],observed['byte_regions']) == (0,0,[],0,[]),'unexpected Reference effect')
        run('native-export-two',export)
        report['prototypes'] = {name:a.word_prototype(generated/('vive_'+name+'.c'),'vive_'+name,1) for name,_ in names}
        for opt,command,path in zip(('0','2'),compile_commands,owned):
            run('native-cc-O'+opt,command);library = C.CDLL(str(path))
            functions = {name:getattr(library,'vive_'+name) for name,_ in names}
            for name,_ in names:
                functions[name].argtypes = [b.WORD,C.POINTER(b.WORD)];functions[name].restype = C.c_bool
            for row,name,field in observations:
                report['active_native'] = dict(opt=opt,id=row['id'],accessor=name);save()
                output = (b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                ok = bool(functions[name](row['inputs'][0],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                report['native'].append(dict(opt=opt,id=row['id'],accessor=name,ok=ok,word=int(output[1]),
                    output_guards=[int(output[0]),int(output[2])],input_unchanged=None));save()
                require(ok and output[1] == expected(row,field),'native literal differs: '+row['id']+'/'+name)
                require((output[0],output[2]) == (b.BEFORE,b.AFTER),'native output guard differs')
            del functions,library
        report['active_native'] = None;guard()
        require((len(report['reference']),len(report['native'])) == (12,24),'incomplete runtime matrix')
        report.update(status='passed',counts=dict(histories=6,reference=12,native=24));code = 0
    except KeyboardInterrupt:
        report.update(status='interrupted',failure='KeyboardInterrupt',child_interrupted=True);code = 130
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout') or report.get('child_interrupted'):
            report['retained_after_interruption'] = [str(p) for p in owned if p.exists()]
        else:
            for path in owned:
                if path.is_file():
                    info = path.stat();report['retired'].append(dict(path=str(path),bytes=info.st_size,allocated=info.st_blocks*512));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
