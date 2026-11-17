"""New handwritten assignment controls: 18 histories, 36/72 observations.

The default lane uses handwritten Core; a separately pinned candidate lane
elaborates frozen logical Source with the same callers. No fault, numeric
default, general rollback policy or native-theorem claim follows.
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
_spec = importlib.util.spec_from_file_location('logical_observation_helpers',HERE.parent/'baseline.py')
b = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(b)
require = b.require


def word_prototype(path,symbol,arity):
    match = re.search(r'(?m)^\s*bool\s+'+re.escape(symbol)+r'\s*\(([^)]*)\)\s*\{',path.read_text())
    require(match is not None,'missing actual bool wrapper: '+symbol)
    args = [part.strip() for part in match.group(1).split(',')]
    types = [r'uint64_t\s+[A-Za-z_]\w*']*arity+[r'uint64_t\s*\*\s*[A-Za-z_]\w*']
    require(len(args) == len(types) and all(re.fullmatch(t,a) for t,a in zip(types,args)),
            'unexpected generated assignment ABI: '+match.group(0))
    return match.group(0)


def expected(row,field):
    return int(row['expected']['ok']) if field == 'status' else row['expected']['value']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--lane',choices=('control','candidate'),default='control')
    parser.add_argument('--tools-source',help='declared source; candidate requires an explicit full commit')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')),'assignment outputs belong under /tmp')
    out.mkdir(parents=True,exist_ok=False)
    lane = 'handwritten-Core-control' if args.lane == 'control' else 'logical-Source-candidate'
    report = dict(status='running',lane=lane,commands=[],reference=[],native=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == git('rev-parse',args.revision).decode().strip(),'HEAD differs')
        if args.lane == 'candidate':
            require(args.tools_source is not None and re.fullmatch(r'[0-9a-fA-F]{40}',args.tools_source),
                    'candidate requires explicit --tools-source FULL40HEXCOMMIT')
            require(git('cat-file','-t',args.tools_source).decode().strip() == 'commit',
                    'candidate tools source must identify an available Git commit')
        tools_source = args.tools_source or '7d47'
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute Lake required')
        require(args.tools.is_absolute(),'absolute tool directory required')
        cc = shutil.which(args.cc)
        require(cc,'system C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        reference_reader = ROOT/'surface/tests/host-ordering/HostReference.lean'
        files = [HERE/'baseline.py',HERE/'CASES.json',HERE/'CALLERS.json',HERE/'controls.vive',
                 HERE/'callers.vive',HERE.parent/'baseline.py',reference_reader]
        if args.lane == 'candidate':
            files.append(HERE/'proposal.vive')
        blobs = {}
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+relative),'selected input differs from Git: '+relative)
            blobs[relative] = git('rev-parse',revision+':'+relative).decode().strip()
        require(not git('status','--porcelain','--untracked-files=no','--',*files).strip(),'selected inputs dirty')
        input_stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in files}
        cases = json.loads((HERE/'CASES.json').read_text())
        callers = json.loads((HERE/'CALLERS.json').read_text())
        families = callers['families']
        require(len(families) == 3,'frozen family count differs')
        exports,rows = [],[]
        for family in families:
            arity = len(family['inputs'])
            require(arity in (2,3) and cases['input_order'][family['cases']] == family['inputs'],'argument order/arity differs')
            histories = cases[family['cases']]
            require(len(histories) == 6,'six histories per family required')
            for field in ('status','value'):
                exports.append((family[field],'vive_'+family[field],arity))
            for row in histories:
                require(len(row['inputs']) == arity and all(type(v) is int and 0 <= v <= b.MAX_WORD for v in row['inputs']),
                        'invalid exact word inputs')
                require(type(row['expected']['ok']) is bool and type(row['expected']['value']) is int and
                        0 <= row['expected']['value'] <= b.MAX_WORD,'invalid literal oracle')
                require(all(expected(row,field) != b.INITIAL for field in ('status','value')),'output sentinel collides with oracle')
                for field in ('status','value'):
                    rows.append((family,row,field,family[field]))
        require(len(exports) == len({name for name,_,_ in exports}) == 6 and len(rows) == 36,'accessor packet differs')
        callee = HERE/('controls.vive' if args.lane == 'control' else 'proposal.vive')
        stem = 'assignments' if args.lane == 'control' else 'candidate'
        program = out/(stem+'.vive')
        program.write_bytes(callee.read_bytes()+b'\n'+(HERE/'callers.vive').read_bytes())
        tape = out/'inputs.json'
        tape.write_text(json.dumps([dict(id=row['id']+'/'+name,procedure=name,
            inputs=[dict(kind='word',value=value) for value in row['inputs']]) for _,row,_,name in rows])+'\n')
        generated = out/'generated'
        export = [tools['nativeC'],'export-many',program,generated,
                  *[value for name,symbol,_ in exports for value in (name,symbol)]]
        compile_commands = []
        for opt in ('0','2'):
            path = out/(stem+'-O'+opt+'.so')
            owned.append(path)
            compile_commands.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                                     *[generated/(symbol+'.c') for _,symbol,_ in exports],'-o',path])
        plan = dict(revision=revision,lane=lane,histories=18,
            expected_counts=dict(reference=36,native=72),families=families,
            materialization=[callee.name,'callers.vive'],program_sha256=hashlib.sha256(program.read_bytes()).hexdigest(),
            check=list(map(str,[tools['vive'],'check',program])),
            reference=list(map(str,[args.lake,'env','lean','--run',reference_reader,program,tape])),
            export=list(map(str,export)),compile=[list(map(str,cmd)) for cmd in compile_commands],
            scope=('New independently handwritten Core controls/callers; no Source candidate execution. '
                   if args.lane == 'control' else
                   'Git-bound logical Source callee plus the same authored Core callers; actual frontend elaboration required. ')+
                  'Eighteen histories repeat through status/value and O0/O2. Internal edited word is observed after either exit; scalar host inputs pass by value. No host input-region, generic rollback policy, fault execution, numeric default, performance, token or native theorem.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=plan['scope'],prebuilt_tools_source_declared=tools_source,
            candidate_executed=args.lane == 'candidate',fault_controls_executed=False,input_blobs=blobs,
            inputs={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in files},
            tools={name:dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()) for name,path in tools.items()},
            build='Prebuilt tools, selected input/tool identity and stat guards; no compiler/Rust build or fresh SDK provenance.')

        def guard():
            require(git('rev-parse','HEAD').decode().strip() == revision,'HEAD changed')
            require(all((path.stat().st_size,path.stat().st_mtime_ns) == stats[name] for name,path in tools.items()),'tool changed')
            require(all((Path(path).stat().st_size,Path(path).stat().st_mtime_ns) == value for path,value in input_stats.items()),'selected input changed')

        def run(label,argv):
            guard()
            command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=ROOT/'core',capture_output=True,text=True,timeout=600)
            except subprocess.TimeoutExpired as error:
                decode = lambda value:value.decode(errors='replace') if isinstance(value,bytes) else value or ''
                report['commands'].append(dict(label=label,argv=command,expected=0,exit=None,status='timeout',
                    stdout=decode(error.stdout),stderr=decode(error.stderr)))
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(dict(label=label,argv=command,expected=0,exit=result.returncode,
                                          stdout=result.stdout,stderr=result.stderr))
            save()
            require(result.returncode == 0,label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        run('Core-admission',plan['check'])
        observations = json.loads(run('Reference',plan['reference']))
        require(len(observations) == 36,'Reference count differs')
        for observed,(family,row,field,name) in zip(observations,rows):
            report['reference'].append(dict(family=family['cases'],id=row['id'],accessor=name,observed=observed))
            require((observed['id'],observed['ok'],observed['words'],observed['fault']) ==
                    (row['id']+'/'+name,True,[expected(row,field)],None),'Reference status/value differs')
            require((observed['allocations'],observed['owners_created'],observed['owners_released'],
                     observed['elements_held'],observed['byte_regions']) == (0,0,[],0,[]),'unexpected Reference effect')
        run('native-export-six',export)
        report['prototypes'] = {name:word_prototype(generated/(symbol+'.c'),symbol,arity) for name,symbol,arity in exports}
        for opt,command,path in zip(('0','2'),compile_commands,owned):
            run('native-cc-O'+opt,command)
            library = C.CDLL(str(path))
            functions = {name:getattr(library,symbol) for name,symbol,_ in exports}
            for name,_,arity in exports:
                functions[name].argtypes = [b.WORD]*arity+[C.POINTER(b.WORD)]
                functions[name].restype = C.c_bool
            for family,row,field,name in rows:
                report['active_native'] = dict(opt=opt,id=row['id'],accessor=name)
                save()
                output = (b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                ok = bool(functions[name](*row['inputs'],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                report['native'].append(dict(opt=opt,family=family['cases'],id=row['id'],accessor=name,
                    ok=ok,word=int(output[1]),output_guards=[int(output[0]),int(output[2])],input_unchanged=None))
                require(ok and output[1] == expected(row,field),'native status/value differs: '+row['id']+'/'+name)
                require((output[0],output[2]) == (b.BEFORE,b.AFTER),'native output guard differs')
            del functions,library
        report['active_native'] = None
        guard()
        require((len(report['reference']),len(report['native'])) == (36,72),'incomplete assignment matrix')
        report.update(status='passed',counts=dict(histories=18,reference=36,native=72))
        code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout'] = [str(path) for path in owned if path.exists()]
        else:
            for path in owned:
                if path.is_file():
                    info = path.stat()
                    report['retired'].append(dict(path=str(path),bytes=info.st_size,allocated=info.st_blocks*512))
                    path.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','lane','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
