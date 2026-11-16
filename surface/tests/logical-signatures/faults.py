"""Admitted fault controls against the frozen complete accessor oracles.

Eight mutant/witness uses replay seven distinct existing CASES histories.
This is 21 Reference / 42 O0/O2 native observations, not new histories or a
candidate frontend, exhaustive requalification, native theorem or cost claim.
"""
import argparse
import ctypes as C
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
_spec = importlib.util.spec_from_file_location('logical_signature_baseline',HERE/'baseline.py')
b = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(b)
require = b.require

RECIPES = {
    'cursor-populated-is-one': ('  eq populated 0 -> fill filled','  eq populated 1 -> filled fill'),
    'cursor-indexed-is-one': ('  eq indexed 0 -> scan reverse_scan','  eq indexed 1 -> reverse_scan scan'),
    'uvarint-premature-bias': ('start:\n  set i 1','start:\n  add value value bias\n  set i 1'),
    'uvarint-shift-before-missing-read': (
        'next:\n  bytes.load octet input i else incomplete\n  shl value value 8',
        'next:\n  shl value value 8\n  bytes.load octet input i else incomplete'),
    'uvarint-stage-error-results': ('incomplete:\n  return err',
                                  'incomplete:\n  set width 0\n  set value 0\n  return err'),
    'uvarint-reject-leading-zero': ('done:\n  add value value bias\n  return ok',
        'done:\n  add value value bias\n  eq first 248 -> check_noncanonical accepted\n'
        'check_noncanonical:\n  eq value 0 -> noncanonical accepted\n'
        'noncanonical:\n  return err\naccepted:\n  return ok'),
    'uvarint-clip-to-u32': ('done:\n  add value value bias',
                          'done:\n  add value value bias\n  and value value 4294967295'),
}


def projection(value,name):
    return b.expected({'expected':value},name)


def compare_tuple(fault,values):
    names = b.CURSOR if fault['id'].startswith('cursor-') else b.UVARINT
    require(set(values) == set(names),'missing family accessor')
    for name in names:
        require(values[name] == projection(fault['faulty'],name),'mutant did not reach frozen faulty output: '+name)
    require(values[names[0]] in (0,1),'invalid internal status word')
    observed = dict(ok=values[names[0]] == 1)
    for name in names[1:]:
        observed[name.split('_',1)[1]] = values[name]
    require(observed == fault['faulty'],'full faulty tuple differs')
    for name in fault['detected_by']:
        require(values[name] != projection(fault['correct'],name),'unchanged oracle failed to detect: '+name)
    for name in fault.get('survives',[]):
        require(values[name] == projection(fault['correct'],name),'frozen surviving observation changed: '+name)
    return observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--tools-source',default='7d47',help='declared prebuilt source, not a fresh build attestation')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')),'fault outputs belong under /tmp')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',commands=[],admitted=[],reference=[],native=[],detections=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == git('rev-parse',args.revision).decode().strip(),'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute Lake required')
        require(args.tools.is_absolute(),'absolute tool directory required')
        cc = shutil.which(args.cc)
        require(cc,'system C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        origins = json.loads((HERE/'controls/ORIGINS.json').read_text())
        for row in origins['controls']:
            require((HERE/row['file']).read_bytes() == git('cat-file','blob',row['git_blob']),'retained control changed')
        for row in origins['observers']:
            require((ROOT/row['path']).read_bytes() == git('cat-file','blob',row['git_blob']),'pinned observer changed')
        files = [HERE/'faults.py',HERE/'baseline.py',HERE/'CASES.json',HERE/'FAULTS.json',
            HERE/'controls/ORIGINS.json',HERE/'controls/backward_next.vive',HERE/'controls/read_uvarint.vive',
            HERE/'callers/backward_next.vive',HERE/'callers/read_uvarint.vive',
            *[ROOT/row['path'] for row in origins['observers']]]
        require(not git('status','--porcelain','--untracked-files=no','--',*files).strip(),'selected inputs dirty')
        input_stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in files}
        cases = json.loads((HERE/'CASES.json').read_text())
        faults = json.loads((HERE/'FAULTS.json').read_text())['rows']
        require(len(faults) == 8 and len({row['id'] for row in faults}) == 8,'fault corpus changed')
        studies = []
        for fault in faults:
            cursor = fault['id'].startswith('cursor-')
            family,names,stem = ('cursor',b.CURSOR,'backward_next') if cursor else ('uvarint',b.UVARINT,'read_uvarint')
            witnesses = [row for row in cases[family] if row['id'] == fault['case']]
            require(len(witnesses) == 1,'one unchanged witness required')
            witness = witnesses[0]
            require(witness['expected'] == fault['correct'] and fault['correct'] != fault['faulty'],
                    'FAULTS does not agree with unchanged CASES')
            old,new = ((fault['core_control_replace_once']['old'],fault['core_control_replace_once']['new'])
                       if fault['id'] == 'cursor-OK4' else RECIPES[fault['id']])
            original = (HERE/'controls'/(stem+'.vive')).read_text()
            require(original.count(old) == 1,'mutation must replace exactly once: '+fault['id'])
            if fault['id'] == 'uvarint-reject-leading-zero':
                require(all(label+':' not in original for label in ('check_noncanonical','noncanonical','accepted')),
                        'new mutation labels are not fresh')
            mutated = original.replace(old,new,1)
            require(mutated != original,'mutant unchanged')
            work = out/fault['id']
            work.mkdir()
            program = work/'mutant.vive'
            program.write_text(mutated+'\n'+(HERE/'callers'/(stem+'.vive')).read_text())
            generated = work/'generated'
            check = [tools['vive'],'check',program]
            export = [tools['nativeC'],'export-many',program,generated,
                      *[value for name in names for value in (name,'vive_'+name)]]
            readers = []
            for name in (['cursor'] if cursor else names):
                tape = work/(name+'-inputs.json')
                if cursor:
                    tape.write_text(json.dumps([dict(id=fault['id']+'/'+entry,procedure=entry,
                        inputs=[dict(kind='word',value=value) for value in witness['inputs']]) for entry in names])+'\n')
                    reader = [args.lake,'env','lean','--run',ROOT/'surface/tests/host-ordering/HostReference.lean',program,tape]
                else:
                    tape.write_text(json.dumps([dict(id=fault['id']+'/'+name,bytes=witness['bytes'],inputs=[],mutable=False)])+'\n')
                    reader = [args.lake,'env','lean','--run',ROOT/'surface/tests/stdlib/bytes/Reference.lean',program,name,tape]
                readers.append((name,reader))
            compile_commands = []
            for opt in ('0','2'):
                library = work/('mutant-O'+opt+'.so')
                owned.append(library)
                command = [cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                           *[generated/('vive_'+name+'.c') for name in names],'-o',library]
                compile_commands.append((opt,library,command))
            studies.append(dict(fault=fault,witness=witness,names=names,cursor=cursor,program=program,
                check=check,export=export,readers=readers,compile=compile_commands,generated=generated,
                replacement=dict(old=old,new=new,count=1),sha256=hashlib.sha256(program.read_bytes()).hexdigest()))
        plan = dict(revision=revision,expected_counts=dict(mutants=8,reference=21,native=42),
            witness_uses=8,distinct_baseline_histories=len({fault['case'] for fault in faults}),
            scope=__doc__,studies=[dict(id=study['fault']['id'],fault=study['fault'],witness=study['witness'],
                replacement=study['replacement'],program_sha256=study['sha256'],
                check=list(map(str,study['check'])),export=list(map(str,study['export'])),
                readers=[list(map(str,cmd)) for _,cmd in study['readers']],
                compile=[list(map(str,cmd)) for _,_,cmd in study['compile']]) for study in studies])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=__doc__,prebuilt_tools_source_declared=args.tools_source,
            provenance='Selected source/tool hashes and stat guards; no compiler build or fresh SDK/import-closure attestation.',
            inputs={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in files},
            tools={name:dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()) for name,path in tools.items()})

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
            fault,witness,names = study['fault'],study['witness'],study['names']
            identity = fault['id']
            run(identity+'-Core-admission',study['check'])
            report['admitted'].append(identity)
            values = {}
            for selected,command in study['readers']:
                observed_rows = json.loads(run(identity+'-'+selected+'-Reference',command))
                wanted = names if study['cursor'] else [selected]
                require(len(observed_rows) == len(wanted),'Reference accessor count differs')
                for name,observed in zip(wanted,observed_rows):
                    report['reference'].append(dict(fault=identity,accessor=name,observed=observed))
                    require((observed['id'],observed['ok'],observed['fault']) ==
                            (identity+'/'+name,True,None),'Reference outer status/fault differs')
                    require(len(observed['words']) == 1,'one full-word accessor required')
                    require((observed['allocations'],observed['owners_created'],observed['owners_released'],observed['elements_held']) ==
                            (0,0,[],0),'unexpected Reference resource effect')
                    if study['cursor']:
                        require(observed['byte_regions'] == [],'cursor has no byte input region')
                    else:
                        require(observed['bytes'] == witness['bytes'] and observed['memory_count'] == 1,'Reference readonly bytes differ')
                    values[name] = observed['words'][0]
            report['detections'].append(dict(fault=identity,lane='Reference',tuple=compare_tuple(fault,values)))
            run(identity+'-native-export',study['export'])
            report.setdefault('prototypes',{})[identity] = {name:b.prototype(study['generated']/('vive_'+name+'.c'),name) for name in names}
            for opt,path,command in study['compile']:
                run(identity+'-cc-O'+opt,command)
                library = C.CDLL(str(path))
                functions = {name:getattr(library,'vive_'+name) for name in names}
                for name,fn in functions.items():
                    fn.argtypes = ([b.WORD]*4+[C.POINTER(b.WORD)] if study['cursor'] else
                                   [C.POINTER(C.c_uint8),C.c_size_t,C.POINTER(b.WORD)])
                    fn.restype = C.c_bool
                report['active_native'] = dict(fault=identity,opt=opt)
                save()
                if study['cursor']:
                    actuals = witness['inputs'][:]
                else:
                    data = b.PREFIX+bytes(witness['bytes'])+b.SUFFIX
                    incoming = (C.c_uint8*len(data)).from_buffer_copy(data)
                    snapshot = bytes(incoming)
                    actuals = [C.cast(C.byref(incoming,len(b.PREFIX)),C.POINTER(C.c_uint8)),len(witness['bytes'])]
                values = {}
                for name in names:
                    output = (b.WORD*3)(b.BEFORE,b.INITIAL,b.AFTER)
                    ok = bool(functions[name](*actuals,C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                    unchanged = None if study['cursor'] else bytes(incoming) == snapshot
                    report['native'].append(dict(fault=identity,opt=opt,accessor=name,ok=ok,
                        word=int(output[1]),output_guards=[int(output[0]),int(output[2])],input_unchanged=unchanged))
                    require(ok,'native accessor must catch ordinary inner ERR')
                    require((output[0],output[2]) == (b.BEFORE,b.AFTER),'native output guard changed')
                    if not study['cursor']:
                        require(unchanged,'native readonly byte backing/canary changed')
                    values[name] = int(output[1])
                report['detections'].append(dict(fault=identity,lane='native',opt=opt,tuple=compare_tuple(fault,values)))
                del functions,library
        report['active_native'] = None
        guard()
        require((len(report['admitted']),len(report['reference']),len(report['native']),len(report['detections'])) ==
                (8,21,42,24),'incomplete fault matrix')
        report.update(status='passed',counts=dict(mutants=8,witness_uses=8,distinct_baseline_histories=7,
                                                 reference=21,native=42,detections=24))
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
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
