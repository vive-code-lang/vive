"""Nine frozen scalar histories across two Source forms and call modes.

Prebuilt tools only: 24 commands,36 Reference/72 native observations,8 libraries.
Owning-return treatment and original baseline refusals remain separate evidence.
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

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HELPER = ROOT/'surface/tests/logical-signatures/assignments/baseline.py'
spec = importlib.util.spec_from_file_location('return_arm_runtime_helpers', HELPER)
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
b,require = a.b,a.require
ARITIES = {'run':2,'refused':1}
FROZEN = {'CASES.json': 'ff2da2ff8554bfc1bb0b76c3adaab4e901e2b263612d4a2101f88655a1113098', 'control.vive': 'b7d59c84e131223c884d9d28d6ebb0e76cd11e8faae8040b83b0af5b695ec25d', 'candidate.vive': '516ff0e01c3414810f37ddeccba67a9063a90f1791ca734bc65372927a240a93'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--revision',required=True)
    parser.add_argument('--tools-source',required=True)
    parser.add_argument('--lake',type=Path,required=True)
    parser.add_argument('--tools',type=Path,default=ROOT/'core/.lake/build/bin')
    parser.add_argument('--cc',default='/usr/bin/cc')
    args = parser.parse_args()
    require(args.output.is_absolute(),'absolute fresh output required')
    out = args.output.resolve()
    require(out != Path('/tmp') and out.is_relative_to(Path('/tmp')),'new /tmp child required')
    out.mkdir(parents=True,exist_ok=False)
    report = dict(status='preparing',commands=[],reference=[],native=[],retired=[])
    owned,code = [],1

    def save():
        (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git',*map(str,argv)],cwd=ROOT)

    try:
        require(all(re.fullmatch('[0-9a-fA-F]{40}',value) for value in (args.revision,args.tools_source)),
                'full source and declared prebuilt-tool commits required')
        revision = git('rev-parse','HEAD').decode().strip()
        require(revision == args.revision.lower(),'HEAD differs')
        require(git('cat-file','-t',args.tools_source).strip() == b'commit','available tools-source commit required')
        require(args.lake.is_absolute() and args.lake.is_file() and args.tools.is_absolute(),'absolute prebuilt tools required')
        cc = shutil.which(args.cc)
        require(cc and Path(cc).is_absolute(),'absolute system C compiler required')
        tools = dict(surfaceCompiler=ROOT/'core/.lake/build/bin/surfaceCompiler',vive=args.tools/'vive',nativeC=args.tools/'nativeC',
                     lake=args.lake,lean=args.lake.parent/'lean',cc=Path(cc),python=Path(sys.executable).resolve())
        require(all(path.is_file() and os.access(path,os.X_OK) for path in tools.values()),'prebuilt executable missing')
        stats = {name:(path.stat().st_size,path.stat().st_mtime_ns) for name,path in tools.items()}
        reader = ROOT/'surface/tests/host-ordering/HostReference.lean'
        files = [Path(__file__).resolve(),HERE/'CASES.json',HERE/'control.vive',HERE/'candidate.vive',
                 HELPER,ROOT/'surface/tests/logical-signatures/baseline.py',reader,ROOT/'surface/vive',
                 *[ROOT/'surface/tools'/name for name in ('export_groups.py','authored_source.py','edit.py','native_frontend.py')]]
        blobs = {}
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            require(path.read_bytes() == git('show',revision+':'+relative),'input differs from Git: '+relative)
            blobs[relative] = git('rev-parse',revision+':'+relative).decode().strip()
        require(all(digest(HERE/name) == value for name,value in FROZEN.items()),'frozen packet bytes changed')
        rows = json.loads((HERE/'CASES.json').read_text())['rows']
        require(len(rows) == len({row['id'] for row in rows}) == 9,'nine unique frozen histories required')
        for row in rows:
            require(row['entry'] in ARITIES and len(row['inputs']) == ARITIES[row['entry']],'literal entry arity differs')
            require(all(type(v) is int and 0 <= v <= b.MAX_WORD for v in row['inputs']),'unsigned64 inputs required')
            expected = row['expected']
            require(type(expected['ok']) is bool and len(expected['words']) == int(expected['ok']),'scalar/trap output shape differs')
            require(all(type(v) is int and 0 <= v <= b.MAX_WORD for v in expected['words']),'full word oracle required')
            require(row['native_sentinel'] == 987654321 and row['native_sentinel'] not in expected['words'],'frozen sentinel differs/collides')
        frozen = {str(path):digest(path) for path in files}
        cells = []
        for source_form in ('control','candidate'):
            for calls in ('inline','shared'):
                directory = out/(source_form+'-'+calls);directory.mkdir()
                source = directory/'source.vive';source.write_bytes((HERE/(source_form+'.vive')).read_bytes())
                frozen[str(source)] = digest(source)
                group,generated = directory/'exports',directory/'generated'
                emit = [ROOT/'surface/vive','emit-core-exports',source,'--entry','run','--entry','refused',
                        '--calls',calls,'--bundle','--output-dir',group]
                compiles = []
                for opt in ('0','2'):
                    library = directory/('return-arms-O'+opt+'.so');owned.append(library)
                    compiles.append([cc,'-std=c11','-shared','-fPIC','-O'+opt,'-I',ROOT/'core/runtime',
                                     *[generated/('vive_return_'+entry+'.c') for entry in ARITIES],'-o',library])
                cells.append(dict(id=directory.name,source=source_form,calls=calls,directory=str(directory),
                    emit=list(map(str,emit)),compile=[list(map(str,argv)) for argv in compiles],
                    core=str(group/'exports.vive'),tape=str(directory/'inputs.json'),generated=str(generated)))
        plan = dict(revision=revision,tools_source_declared=args.tools_source,histories=9,
            expected_counts=dict(commands=24,reference=36,native=72,libraries=8),arities=ARITIES,cells=cells,
            literal_oracles=rows,source_hashes=FROZEN,
            remaining_commands='Per cell: prebuilt Core check of exports.vive; HostReference with manifest core_entry names; nativeC export-many; two frozen C commands.',
            scope='Same nine histories repeated through both Source forms, inline/shared and O0/O2. No new histories, owning profile, cost, native theorem or compiler build.')
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(status='running',revision=revision,tools_source_declared=args.tools_source,input_blobs=blobs,
            input_hashes=frozen,scope=plan['scope'],tools={name:dict(path=str(path),sha256=digest(path),
                size=stats[name][0],mtime_ns=stats[name][1]) for name,path in tools.items()},
            build='Prebuilt-tool source association and selected Git/hash/stat guards; not a fresh build/SDK attestation.')
        save()

        def guard():
            require(git('rev-parse','HEAD').decode().strip() == revision,'HEAD changed')
            require(all((path.stat().st_size,path.stat().st_mtime_ns) == stats[name] for name,path in tools.items()),'tool changed')
            require(all(digest(Path(path)) == value for path,value in frozen.items()),'selected input changed')

        def run(label,argv):
            guard();command=list(map(str,argv));started=time.monotonic()
            env = dict(os.environ,PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''),PYTHONDONTWRITEBYTECODE='1')
            with subprocess.Popen(command,cwd=ROOT/'core',env=env,text=True,stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,start_new_session=True) as child:
                interrupted,timed_out = False,False
                try: stdout,stderr = child.communicate(timeout=600)
                except (KeyboardInterrupt,subprocess.TimeoutExpired) as error:
                    interrupted,timed_out = isinstance(error,KeyboardInterrupt),isinstance(error,subprocess.TimeoutExpired)
                    os.killpg(child.pid,signal.SIGKILL);stdout,stderr = child.communicate()
                record = dict(label=label,argv=command,expected_exit=0,actual_exit=child.returncode,
                    stdout=stdout,stderr=stderr,seconds=time.monotonic()-started,interrupted=interrupted,timed_out=timed_out)
            report['commands'].append(record);save()
            (out/(label+'.stdout')).write_text(stdout);(out/(label+'.stderr')).write_text(stderr)
            if interrupted: raise KeyboardInterrupt
            if timed_out: report['child_timeout']=True;raise TimeoutError(label)
            require(record['actual_exit'] == 0,label+': unexpected exit '+str(record['actual_exit']));guard()
            return stdout

        for cell in cells:
            label = cell['id'];directory=Path(cell['directory']);group=directory/'exports'
            run(label+'-emit',cell['emit'])
            manifest = json.loads((group/'manifest.json').read_text())
            products = {row['entry']:row for row in manifest['entries']}
            require(set(products) == set(ARITIES) and manifest['core_module'] == 'exports.vive','export group differs')
            require(len({row['core_entry'] for row in products.values()}) == 2,'Core export roots collide')
            program,tape,generated = Path(cell['core']),Path(cell['tape']),Path(cell['generated'])
            tape.write_text(json.dumps([dict(id=row['id'],procedure=products[row['entry']]['core_entry'],
                inputs=[dict(kind='word',value=v) for v in row['inputs']]) for row in rows])+'\n')
            for path in [*sorted(group.iterdir()),tape]:
                if path.is_file(): frozen[str(path)] = digest(path)
            run(label+'-Core-check',[tools['vive'],'check',program])
            observed = json.loads(run(label+'-Reference',[args.lake,'env','lean','--run',reader,program,tape]))
            require(len(observed) == 9,'Reference count differs')
            for actual,row in zip(observed,rows):
                report['reference'].append(dict(cell=label,id=row['id'],observed=actual));save()
                require((actual['id'],actual['ok'],actual['words'],actual['fault']) ==
                        (row['id'],row['expected']['ok'],row['expected']['words'],None),'Reference literal differs')
                require((actual['allocations'],actual['owners_created'],actual['owners_released'],
                         actual['elements_held'],actual['byte_regions']) == (0,0,[],0,[]),'unexpected Reference effect')
            exports = [value for entry in ARITIES for value in (products[entry]['core_entry'],'vive_return_'+entry)]
            run(label+'-native-export',[tools['nativeC'],'export-many',program,generated,*exports])
            cell['prototypes'] = {entry:a.word_prototype(generated/('vive_return_'+entry+'.c'),
                'vive_return_'+entry,arity) for entry,arity in ARITIES.items()}
            for path in generated.iterdir():
                if path.is_file(): frozen[str(path)] = digest(path)
            for opt,command in zip(('0','2'),cell['compile']):
                run(label+'-cc-O'+opt,command)
                library_path = directory/('return-arms-O'+opt+'.so')
                library = C.CDLL(str(library_path))
                functions = {entry:getattr(library,'vive_return_'+entry) for entry in ARITIES}
                for entry,arity in ARITIES.items():
                    functions[entry].argtypes = [b.WORD]*arity+[C.POINTER(b.WORD)]
                    functions[entry].restype = C.c_bool
                for row in rows:
                    report['active_native'] = dict(cell=label,opt=opt,id=row['id']);save()
                    output = (b.WORD*3)(b.BEFORE,row['native_sentinel'],b.AFTER)
                    ok = bool(functions[row['entry']](*row['inputs'],C.cast(C.byref(output,C.sizeof(b.WORD)),C.POINTER(b.WORD))))
                    report['native'].append(dict(cell=label,opt=opt,id=row['id'],ok=ok,word=int(output[1]),
                        output_guards=[int(output[0]),int(output[2])],input_memory_claim=None));save()
                    expected_word = row['expected']['words'][0] if row['expected']['ok'] else row['native_sentinel']
                    require(ok == row['expected']['ok'] and output[1] == expected_word,'native bool/word/sentinel differs: '+row['id'])
                    require((output[0],output[2]) == (b.BEFORE,b.AFTER),'native output guard differs')
                del functions,library
            report['active_native'] = None;save();guard()
        require((len(report['commands']),len(report['reference']),len(report['native'])) == (24,36,72),'incomplete matrix')
        report.update(status='passed',counts=plan['expected_counts'],cells=cells);code = 0
    except KeyboardInterrupt:
        report.update(status='interrupted',failure='KeyboardInterrupt');code = 130
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        # All synchronous native calls/children have finished before this cleanup.
        for path in owned:
            if path.is_file():
                info=path.stat();report['retired'].append(dict(path=str(path),bytes=info.st_size,allocated=info.st_blocks*512));path.unlink()
        save();(out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
