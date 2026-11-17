"""Five frozen accessors through retained Core or a separately pinned candidate.

The default control uses retained plain Core; candidate uses actual proposed
Source with the same callers. Seventy-nine histories produce 221 Reference and
442 O0/O2 native accessor observations in either separately identified lane.
"""
import argparse
import ctypes as C
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WORD = C.c_uint64
MAX_WORD = 2**64-1
CURSOR = ('cursor_status','cursor_action')
UVARINT = ('uvarint_status','uvarint_width','uvarint_value')
NAMES = CURSOR+UVARINT
PREFIX, SUFFIX = bytes.fromhex('a55a3c'), bytes.fromhex('c35aa6')
BEFORE, AFTER, INITIAL = 0x1122334455667788, 0x8877665544332211, 0xdeadbeefcafebabe


def require(value, message):
    if not value:
        raise ValueError(message)


def expected(row, accessor):
    field = accessor.split('_',1)[1]
    return int(row['expected']['ok']) if field == 'status' else row['expected'][field]


def prototype(path, name):
    symbol = 'vive_'+name
    match = re.search(r'(?m)^\s*bool\s+'+re.escape(symbol)+r'\s*\(([^)]*)\)\s*\{',path.read_text())
    require(match is not None,'missing bool C wrapper: '+symbol)
    args = [part.strip() for part in match.group(1).split(',')]
    word = r'uint64_t\s+[A-Za-z_]\w*'
    output = r'uint64_t\s*\*\s*[A-Za-z_]\w*'
    types = ([word]*4+[output] if name in CURSOR else
             [r'const\s+uint8_t\s*\*\s*[A-Za-z_]\w*',r'size_t\s+[A-Za-z_]\w*',output])
    require(len(args) == len(types) and all(re.fullmatch(t,a) for t,a in zip(types,args)),
            'unexpected generated C ABI: '+match.group(0))
    return match.group(0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--lane',choices=('control','candidate'),default='control')
    parser.add_argument('--tools-source',help='declared prebuilt source; candidate requires an explicit full commit')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')),'baseline outputs belong under /tmp')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='running',lane=args.lane,commands=[],reference=[],native=[],retired=[])
    owned, code = [], 1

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
        callee_dir = 'controls' if args.lane == 'control' else 'proposals'
        stem = 'baseline' if args.lane == 'control' else 'candidate'
        candidate_sources = {}
        if args.lane == 'candidate':
            for name in ('backward_next.vive','read_uvarint.vive'):
                path = HERE/callee_dir/name
                selected = path.relative_to(ROOT).as_posix()
                require(path.read_bytes() == git('show',revision+':'+selected),
                        'candidate proposal differs from pinned Git source: '+selected)
                candidate_sources[selected] = git('rev-parse',revision+':'+selected).decode().strip()
        require(args.lake.is_absolute() and args.lake.is_file(),'absolute Lake required')
        require(args.tools.is_absolute(),'absolute tool directory required')
        cc = shutil.which(args.cc)
        require(cc,'system C compiler required')
        tools = dict(vive=args.tools/'vive',nativeC=args.tools/'nativeC',lake=args.lake,
                     lean=args.lake.parent/'lean',cc=Path(cc))
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        origins = json.loads((HERE/'controls/ORIGINS.json').read_text())
        for row in origins['controls']:
            require((HERE/row['file']).read_bytes() == git('cat-file','blob',row['git_blob']),
                    'retained Core blob differs: '+row['file'])
        for row in origins['observers']:
            require((ROOT/row['path']).read_bytes() == git('cat-file','blob',row['git_blob']),
                    'pinned observer differs: '+row['path'])
        files = [HERE/'baseline.py',HERE/'CASES.json',HERE/'CALLERS.json',HERE/'controls/ORIGINS.json',
                 HERE/'controls/backward_next.vive',HERE/'callers/backward_next.vive',
                 HERE/'controls/read_uvarint.vive',HERE/'callers/read_uvarint.vive',
                 *[ROOT/row['path'] for row in origins['observers']]]
        if args.lane == 'candidate':
            files += [HERE/'proposals/backward_next.vive',HERE/'proposals/read_uvarint.vive']
        require(not git('status','--porcelain','--untracked-files=no','--',*files).strip(),'selected inputs dirty')
        input_stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns) for path in files}
        cases = json.loads((HERE/'CASES.json').read_text())
        require(len(cases['cursor']) == 16 and len(cases['uvarint']) == 63,'frozen cohort changed')
        for row in cases['cursor']:
            require(len(row['inputs']) == 4 and all(type(x) is int and 0 <= x <= MAX_WORD for x in row['inputs']),
                    'invalid exact cursor inputs')
        for row in cases['uvarint']:
            require(all(type(x) is int and 0 <= x <= 255 for x in row['bytes']),'invalid exact octets')
        for family,names in (('cursor',CURSOR),('uvarint',UVARINT)):
            for row in cases[family]:
                require(type(row['expected']['ok']) is bool,'invalid internal status oracle')
                require(all(type(expected(row,name)) is int and 0 <= expected(row,name) <= MAX_WORD and
                            expected(row,name) != INITIAL for name in names),'invalid output/sentinel oracle')
        program = out/(stem+'.vive')
        parts = [HERE/callee_dir/'backward_next.vive',HERE/'callers/backward_next.vive',
                 HERE/callee_dir/'read_uvarint.vive',HERE/'callers/read_uvarint.vive']
        # Candidate bytes go directly to Compiler.load through normal check,
        # Reference and NativeC routes. No replacement with generated/manual Core.
        program.write_bytes(b'\n'.join(path.read_bytes() for path in parts))
        cursor_tape = out/'cursor-inputs.json'
        cursor_tape.write_text(json.dumps([dict(id=row['id']+'/'+name,procedure=name,
            inputs=[dict(kind='word',value=value) for value in row['inputs']])
            for row in cases['cursor'] for name in CURSOR])+'\n')
        byte_tapes = {}
        for name in UVARINT:
            path = out/(name+'-inputs.json')
            path.write_text(json.dumps([dict(id=row['id']+'/'+name,bytes=row['bytes'],inputs=[],mutable=False)
                for row in cases['uvarint']])+'\n')
            byte_tapes[name] = path
        generated = out/'generated'
        export = [tools['nativeC'],'export-many',program,generated,
                  *[value for name in NAMES for value in (name,'vive_'+name)]]
        compile_commands = []
        for opt in ('0','2'):
            library = out/(stem+'-O'+opt+'.so')
            owned.append(library)
            compile_commands.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                *[generated/('vive_'+name+'.c') for name in NAMES],'-o',library])
        plan = dict(revision=revision,lane=args.lane,
            candidate_sources=candidate_sources,tools_source_declared=tools_source,
            histories=dict(cursor=16,uvarint=63,total=79),
            accessors=list(NAMES),expected_counts=dict(reference=221,native=442),
            materialization=[str(path.relative_to(ROOT)) for path in parts],
            program_sha256=hashlib.sha256(program.read_bytes()).hexdigest(),
            core_check=list(map(str,[tools['vive'],'check',program])),
            cursor_reference=list(map(str,[args.lake,'env','lean','--run',
                ROOT/'surface/tests/host-ordering/HostReference.lean',program,cursor_tape])),
            uvarint_reference={name:list(map(str,[args.lake,'env','lean','--run',
                ROOT/'surface/tests/stdlib/bytes/Reference.lean',program,name,byte_tapes[name]])) for name in UVARINT},
            export=list(map(str,export)),compile=[list(map(str,cmd)) for cmd in compile_commands],
            memory=dict(prefix=PREFIX.hex(),suffix=SUFFIX.hex(),output_before=hex(BEFORE),
                        output_after=hex(AFTER),output_initial=hex(INITIAL)),
            scope=('Positive retained Core/caller baseline only. Repeated pure accessors and optimization levels are observations, not new histories. No proposed syntax, fault-control execution, native theorem, performance or token claim.'
                if args.lane == 'control' else
                'Candidate logical Source plus the same authored Core callers, loaded by the declared new compiler. Not the retained Core baseline; source elaboration is required by the normal Compiler.load route. Same79histories/221Reference/442native observations; no fault-control, native theorem, performance or token claim.'),
            candidate_assumption=None if args.lane == 'control' else
                'The selected compiler must actually accept mixed proposed fn Source and Core proc callers; unsupported input must fail normally. No fallback/generated-Core substitution is implemented.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision,scope=plan['scope'],fault_controls_executed=False,
            prebuilt_tools_source_declared=tools_source,candidate_sources=candidate_sources,
            build='Prebuilt tools only; selected inputs/tool hashes and stat guards. No fresh SDK/import-closure provenance or compiler build claimed.',
            inputs={str(path):hashlib.sha256(path.read_bytes()).hexdigest() for path in files},
            tools={name:dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest())
                   for name,path in tools.items()},origins=origins)

        def guard():
            require(git('rev-parse','HEAD').decode().strip() == revision,'HEAD changed')
            require(all((path.stat().st_size,path.stat().st_mtime_ns) == stats[name]
                        for name,path in tools.items()),'tool changed')
            require(all((Path(path).stat().st_size,Path(path).stat().st_mtime_ns) == value
                        for path,value in input_stats.items()),'selected input changed')

        def run(label,argv):
            if args.lane == 'candidate':
                label = 'candidate-'+label
            guard()
            command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=ROOT/'core',capture_output=True,text=True,timeout=600)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value,bytes) else value or ''
                report['commands'].append(dict(label=label,argv=command,expected=0,
                    exit=None,status='timeout',stdout=decoded(error.stdout),stderr=decoded(error.stderr)))
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(dict(label=label,argv=command,expected=0,
                exit=result.returncode,stdout=result.stdout,stderr=result.stderr))
            save()
            require(result.returncode == 0,label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        def compare_reference(rows,wants,byte_rows=False):
            require(len(rows) == len(wants),'Reference observation count differs')
            for observed,(row,name) in zip(rows,wants):
                report['reference'].append(dict(id=row['id'],accessor=name,observed=observed))
                require((observed['id'],observed['ok'],observed['words'],observed['fault']) ==
                    (row['id']+'/'+name,True,[expected(row,name)],None),'Reference word/status differs')
                require((observed['allocations'],observed['owners_created'],observed['owners_released'],
                    observed['elements_held']) == (0,0,[],0),'unexpected Reference resource effect')
                if byte_rows:
                    require(observed['bytes'] == row['bytes'] and observed['memory_count'] == 1,'readonly Reference octets differ')
                else:
                    require(observed['byte_regions'] == [],'cursor unexpectedly observed byte memory')

        run('Core-admission',[tools['vive'],'check',program])
        observed = json.loads(run('cursor-Reference',[args.lake,'env','lean','--run',
            ROOT/'surface/tests/host-ordering/HostReference.lean',program,cursor_tape]))
        compare_reference(observed,[(row,name) for row in cases['cursor'] for name in CURSOR])
        for name in UVARINT:
            observed = json.loads(run(name+'-Reference',[args.lake,'env','lean','--run',
                ROOT/'surface/tests/stdlib/bytes/Reference.lean',program,name,byte_tapes[name]]))
            compare_reference(observed,[(row,name) for row in cases['uvarint']],byte_rows=True)
        run('native-export-five',export)
        report['prototypes'] = {name:prototype(generated/('vive_'+name+'.c'),name) for name in NAMES}
        for opt,command,library_path in zip(('0','2'),compile_commands,owned):
            run('native-cc-O'+opt,command)
            library = C.CDLL(str(library_path))
            functions = {name:getattr(library,'vive_'+name) for name in NAMES}
            for name,fn in functions.items():
                fn.argtypes = ([WORD]*4+[C.POINTER(WORD)] if name in CURSOR else
                               [C.POINTER(C.c_uint8),C.c_size_t,C.POINTER(WORD)])
                fn.restype = C.c_bool
            for family,names in (('cursor',CURSOR),('uvarint',UVARINT)):
                for row in cases[family]:
                    report['active_native'] = dict(opt=opt,id=row['id'])
                    save()
                    if family == 'cursor':
                        # These arguments cross the ABI by value. No input
                        # memory region is passed or claimed to be observed.
                        actuals = row['inputs'][:]
                    else:
                        data = PREFIX+bytes(row['bytes'])+SUFFIX
                        incoming = (C.c_uint8*len(data)).from_buffer_copy(data)
                        snapshot = bytes(incoming)
                        actuals = [C.cast(C.byref(incoming,len(PREFIX)),C.POINTER(C.c_uint8)),len(row['bytes'])]
                    for name in names:
                        output = (WORD*3)(BEFORE,INITIAL,AFTER)
                        ok = bool(functions[name](*actuals,C.cast(C.byref(output,C.sizeof(WORD)),C.POINTER(WORD))))
                        unchanged = bytes(incoming) == snapshot if family == 'uvarint' else None
                        observed = dict(opt=opt,id=row['id'],accessor=name,ok=ok,word=int(output[1]),
                            output_guards=[int(output[0]),int(output[2])],input_unchanged=unchanged)
                        report['native'].append(observed)
                        require(ok and output[1] == expected(row,name),'native accessor word/status differs: '+row['id']+'/'+name)
                        require((output[0],output[2]) == (BEFORE,AFTER),'native output canary differs')
                        if family == 'uvarint':
                            require(unchanged,'native readonly backing/canary differs')
            del functions,library
        report['active_native'] = None
        guard()
        require((len(report['reference']),len(report['native'])) == (221,442),'incomplete accessor matrix')
        report.update(status='passed',counts=dict(histories=79,reference=221,native=442))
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
