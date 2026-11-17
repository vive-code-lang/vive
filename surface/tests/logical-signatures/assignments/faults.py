"""Admitted assignment publication faults: three reused witnesses, 6/12 observations."""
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
_spec = importlib.util.spec_from_file_location('assignment_observation_baseline',HERE/'baseline.py')
a = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(a)
b = a.b
require = a.require


def tuple_check(fault,family,values):
    require(set(values) == {family['status'],family['value']},'both accessors required')
    status,value = values[family['status']],values[family['value']]
    require(status == 0,'mutant must preserve ordinary inner ERR')
    observed = dict(ok=status == 1,value=value)
    require(observed == fault['faulty'],'mutant did not reach frozen full faulty tuple')
    for name in fault['detected_by']:
        field = 'status' if name == family['status'] else 'value'
        require(values[name] != a.expected({'expected':fault['correct']},field),'complete oracle failed to detect '+name)
    for name in fault['survives']:
        field = 'status' if name == family['status'] else 'value'
        require(values[name] == a.expected({'expected':fault['correct']},field),'declared surviving observation differs')
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--tools-source',required=True,help='FULL40HEX declared compiler source commit')
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')),'fault outputs belong under /tmp')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',lane='handwritten-Core-fault-controls',commands=[],admitted=[],
                  reference=[],native=[],detections=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == git('rev-parse',args.revision).decode().strip(),'HEAD differs')
        require(re.fullmatch(r'[0-9a-fA-F]{40}',args.tools_source),'full compiler source commit required')
        require(git('cat-file','-t',args.tools_source).decode().strip() == 'commit','compiler source must be an available commit')
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute Lake required')
        require(args.tools.is_absolute(),'absolute tool directory required')
        cc = shutil.which(args.cc)
        require(cc,'system C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        reader = ROOT/'surface/tests/host-ordering/HostReference.lean'
        files = [HERE/'faults.py',HERE/'FAULTS.json',HERE/'CASES.json',HERE/'CALLERS.json',
                 HERE/'controls.vive',HERE/'callers.vive',HERE/'baseline.py',HERE.parent/'baseline.py',reader]
        blobs = {}
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+relative),'selected input differs from pinned Git source')
            blobs[relative] = git('rev-parse',revision+':'+relative).decode().strip()
        require(not git('status','--porcelain','--untracked-files=no','--',*files).strip(),'selected inputs dirty')
        input_stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in files}
        cases = json.loads((HERE/'CASES.json').read_text())
        families = {family['cases']:family for family in json.loads((HERE/'CALLERS.json').read_text())['families']}
        faults = json.loads((HERE/'FAULTS.json').read_text())['rows']
        require(len(faults) == 3 and len({row['id'] for row in faults}) == 3,'frozen fault count differs')
        control = (HERE/'controls.vive').read_text()
        caller = (HERE/'callers.vive').read_text()
        studies = []
        for fault in faults:
            family = families[fault['family']]
            matches = [row for row in cases[fault['family']] if row['id'] == fault['case']]
            require(len(matches) == 1,'one unchanged witness required')
            witness = matches[0]
            require(witness['expected'] == fault['correct'] and fault['correct'] != fault['faulty'],'correct oracle changed')
            require(fault['correct']['ok'] is False and fault['faulty']['ok'] is False,'all witnesses preserve ERR')
            arity = len(family['inputs'])
            require(arity in (2,3) and len(witness['inputs']) == arity,'argument arity differs')
            require(all(type(value) is int and 0 <= value <= b.MAX_WORD for value in witness['inputs']),'invalid exact inputs')
            names = [family['status'],family['value']]
            require(set(fault['detected_by']) <= set(names) and set(fault['survives']) <= set(names),'unknown oracle accessor')
            old,new = fault['core_control_replace_once']['old'],fault['core_control_replace_once']['new']
            require(control.count(old) == 1 and old != new,'mutation must replace exactly once')
            work = out/fault['id']
            work.mkdir()
            program = work/'mutant.vive'
            program.write_text(control.replace(old,new,1)+'\n'+caller)
            tape = work/'inputs.json'
            tape.write_text(json.dumps([dict(id=fault['id']+'/'+name,procedure=name,
                inputs=[dict(kind='word',value=value) for value in witness['inputs']]) for name in names])+'\n')
            generated = work/'generated'
            check = [tools['vive'],'check',program]
            reference = [args.lake,'env','lean','--run',reader,program,tape]
            export = [tools['nativeC'],'export-many',program,generated,
                      *[value for name in names for value in (name,'vive_'+name)]]
            compile_commands = []
            for opt in ('0','2'):
                path = work/('mutant-O'+opt+'.so')
                owned.append(path)
                compile_commands.append((opt,path,[cc,'-std=c11','-shared','-fPIC','-O'+opt,
                    '-I',ROOT/'core/runtime',*[generated/('vive_'+name+'.c') for name in names],'-o',path]))
            studies.append(dict(fault=fault,family=family,witness=witness,names=names,arity=arity,
                check=check,reference=reference,export=export,compile=compile_commands,generated=generated,
                program_sha256=hashlib.sha256(program.read_bytes()).hexdigest()))
        plan = dict(revision=revision,compiler_source_declared=args.tools_source,
            lane='handwritten-Core-fault-controls',expected_counts=dict(mutants=3,witness_uses=3,reference=6,native=12),
            scope='Three admitted plain Core counter-controls over unchanged assignment witnesses. Every inner status remains ERR; wrong complete destination values are detected. Native scalar inputs pass by value, no input-region/rollback/numeric-default/general theorem/performance/task-cost claim.',
            studies=[dict(fault=study['fault'],witness=study['witness'],program_sha256=study['program_sha256'],
                check=list(map(str,study['check'])),reference=list(map(str,study['reference'])),export=list(map(str,study['export'])),
                compile=[list(map(str,command)) for _,_,command in study['compile']]) for study in studies])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=plan['scope'],compiler_source_declared=args.tools_source,
            input_blobs=blobs,inputs={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in files},
            tools={name:dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()) for name,path in tools.items()},
            build='Prebuilt tools; selected source/tool identity and stat guards, not fresh compiler/SDK build attestation.')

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

        for study in studies:
            fault,family,names = study['fault'],study['family'],study['names']
            identity = fault['id']
            run(identity+'-Core-admission',study['check'])
            report['admitted'].append(identity)
            observed_rows = json.loads(run(identity+'-Reference',study['reference']))
            require(len(observed_rows) == 2,'both Reference accessors required')
            values = {}
            for name,observed in zip(names,observed_rows):
                report['reference'].append(dict(fault=identity,accessor=name,observed=observed))
                require((observed['id'],observed['ok'],observed['fault']) == (identity+'/'+name,True,None),'Reference outer status/fault differs')
                require(len(observed['words']) == 1,'one complete returned word required')
                require((observed['allocations'],observed['owners_created'],observed['owners_released'],
                    observed['elements_held'],observed['byte_regions']) == (0,0,[],0,[]),'unexpected Reference effect')
                values[name] = observed['words'][0]
            report['detections'].append(dict(fault=identity,lane='Reference',tuple=tuple_check(fault,family,values)))
            run(identity+'-native-export',study['export'])
            report.setdefault('prototypes',{})[identity] = {name:a.word_prototype(
                study['generated']/('vive_'+name+'.c'),'vive_'+name,study['arity']) for name in names}
            for opt,path,command in study['compile']:
                run(identity+'-cc-O'+opt,command)
                library = C.CDLL(str(path))
                functions = {name:getattr(library,'vive_'+name) for name in names}
                for fn in functions.values():
                    fn.argtypes = [b.WORD]*study['arity']+[C.POINTER(b.WORD)]
                    fn.restype = C.c_bool
                report['active_native'] = dict(fault=identity,opt=opt)
                save()
                values = {}
                for name in names:
                    output = (b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                    ok = bool(functions[name](*study['witness']['inputs'],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                    report['native'].append(dict(fault=identity,opt=opt,accessor=name,ok=ok,word=int(output[1]),
                        output_guards=[int(output[0]),int(output[2])],input_unchanged=None))
                    require(ok,'outer accessor must catch ordinary ERR')
                    require((output[0],output[2]) == (b.BEFORE,b.AFTER),'native output guard changed')
                    values[name] = int(output[1])
                report['detections'].append(dict(fault=identity,lane='native',opt=opt,tuple=tuple_check(fault,family,values)))
                del functions,library
        report['active_native'] = None
        guard()
        require((len(report['admitted']),len(report['reference']),len(report['native']),len(report['detections'])) ==
                (3,6,12,9),'incomplete assignment fault matrix')
        report.update(status='passed',counts=dict(mutants=3,witness_uses=3,reference=6,native=12,detections=9))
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
