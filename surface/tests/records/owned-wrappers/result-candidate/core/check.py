"""Replay a frozen hand-authored Core representation seam; no Source admission."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
CORE = ROOT / 'core'


def require(value, message):
    if not value: raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], pointer=[], value=[], retired=[], products=[], limits='Three handwritten Core controls, not Source frontend admission or extra Source histories. Both represented arms use Core ok; failure is separate. No allocator/free counts, owner IDs, timing or theorem claim. Root original25procedure admission is separate prior context.')
    owned = []; exit_code = 1
    def git(*args): return subprocess.check_output(['git', *map(str, args)], cwd=ROOT, text=True).strip()
    def save(): (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    try:
        head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        hp = ROOT / 'surface/tests/resources/stack-four/check.py'; np = ROOT / 'surface/tests/records/native/check.py'
        helper, reuse = load('owning_core_guard', hp), load('owning_core_consumer', np)
        identity, guarded, stat = helper.identity, helper.guarded_identity, helper.stat_identity
        pins = [('63000f137', HERE / n) for n in ('witness.vive', 'CASES.json', 'README.md')] + [('3bb5b8990', hp), ('948344a7d', np)]
        for revision, path in pins:
            require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), 'frozen input changed')
        packet = json.loads((HERE / 'CASES.json').read_text()); cases = packet['cases']; source = HERE / 'witness.vive'
        require(len(cases) == 3 and len(packet['static_controls']) == 1, 'frozen cohort changed')
        plans = {'probe':dict(inputs=1, outputs=2, output_formals=['tag', 'value'])}
        physical = [dict(id=c['id'], entry='probe', flat_inputs=c['inputs'], expected={form + '_root':dict(ok=c['expected']['ok'], words=c['expected']['words'] if c['expected']['ok'] else ([987654321,987654322] if form == 'pointer' else [0,0])) for form in ('pointer','value')}) for c in cases]
        reader = out / 'Reference.lean'; text = helper.REFERENCE.read_text(); selector = '("fault", toJson result.fault)'; require(text.count(selector) == 1, 'reader selector changed')
        reader.write_text(text.replace(selector, selector + ', ("reference_elements_held", toJson result.elementsHeld)', 1))
        roots, modules, sdk = helper.lean_project_closure()
        paths = [p for _,p in pins] + [HERE / 'check.py', helper.REFERENCE, CORE / 'lean-toolchain'] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
        paths += [ROOT / p for p in git('ls-files', 'surface/tools', 'surface/compiler').splitlines() if Path(p).suffix in ('.py','.lean')]
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources dirty')
        inputs = {str(p):guarded(p) for p in sorted(set(paths))}; inputs[str(reader)] = guarded(reader)
        artifacts = {n:guarded(v['artifact']) for n,v in modules.items()}
        tools = {n:CORE / '.lake/build/bin' / n for n in ('vive','nativeC','declarations')}; tools.update(cc=Path(cc),lake=args.lake,lean=args.lake.parent/'lean',python=Path(sys.executable).resolve())
        before = {n:dict(path=str(p),**guarded(p)) for n,p in tools.items()}; snapshot = None
        report.update(revision=head, core_tree=git('rev-parse','HEAD:core'), inputs=inputs, tools_before=before, packet=packet, freezes=[dict(revision=r,path=str(p.relative_to(ROOT))) for r,p in pins], build_provenance='UNKNOWN prebuilt executable association; no automatic build', lean_closure=dict(roots=roots,modules={n:dict(source=str(v['source']),imports=v['imports']) for n,v in modules.items()},artifacts_before=artifacts,sdk_boundaries=sdk))
        def guard():
            require(git('rev-parse','HEAD') == head and not git('status','--porcelain','--untracked-files=no','--','core'), 'HEAD/Core changed')
            require(all(stat(Path(n)) == v['stat'] for n,v in inputs.items()), 'input changed')
            require(all(stat(tools[n]) == v['stat'] for n,v in before.items()), 'tool changed')
            require(all(stat(modules[n]['artifact']) == v['stat'] for n,v in artifacts.items()), 'Lean artifact changed')
            if snapshot is not None: snapshot.check_bytes()
        env = dict(os.environ,LC_ALL='C',PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))
        def run(label,argv,expected=0):
            guard(); r = subprocess.run(list(map(str,argv)),cwd=CORE,env=env,text=True,capture_output=True,timeout=600)
            report['commands'].append(dict(label=label,argv=list(map(str,argv)),exit=r.returncode,stdout=r.stdout,stderr=r.stderr)); save()
            require(r.returncode == expected,f'{label}: unexpected exit {r.returncode}'); guard(); return r
        snapshot = helper.decode(source,json.loads(run('witness-snapshot-before',[tools['declarations'],'--snapshot',source]).stdout))
        report['provider_snapshot'] = dict(entry=snapshot.entry,revision=snapshot.revision,sources=snapshot.sources,interface=snapshot.interface)
        for name,_ in snapshot.sources: inputs[name] = guarded(Path(name))
        run('core-admission',[tools['vive'],'check',source])
        observed = [json.loads(line) for line in run('reference',[args.lake,'env','lean','--run',reader,source,'probe',*[','.join(map(str,c['inputs'])) for c in cases]]).stdout.splitlines()]
        wanted = [dict(inputs=c['inputs'],**c['expected']) for c in cases]; require(observed == wanted,'Reference words/status/heap differ'); report['reference'] = observed
        first = source.read_text().splitlines()[0]; target = (HERE / first.removeprefix('import ')).resolve(strict=True)
        require(target == (ROOT / packet['provider']).resolve(strict=True) and str(target) in dict(snapshot.sources),'resolved provider differs')
        actor = packet['static_controls'][0]; require(actor['construction'] == 'append-to-witness-in-same-module','static recipe changed')
        bad = out / 'leak.vive'; bad.write_text(source.read_text().replace(first,'import '+os.path.relpath(target,out),1)+actor['source']); inputs[str(bad)] = guarded(bad)
        refusal = run('leaked-payload-static',[tools['vive'],'check',bad],actor['expected_check_exit'])
        require("'box' must be vacant" in refusal.stderr,'refusal must identify live resource payload, not import/syntax failure')
        for form in ('pointer','value'):
            directory = out / form; flags = ['--value-root','vive_orc_probe'] if form == 'value' else []
            run(form+'-export',[tools['nativeC'],'export-many',source,directory,'probe','vive_orc_probe',*flags])
            bindings = {'probe':reuse.value_binding(directory/'vive_orc_probe.h','vive_orc_probe',plans['probe'])} if form == 'value' else None
            caller = directory/'consumer.c'; caller.write_text(reuse.consumer(physical,plans,bindings=bindings).replace('vive_r411_','vive_orc_'))
            header = directory/'pointer-contract.h'
            if form == 'pointer': header.write_text(reuse.pointer_header(plans).replace('vive_r411_','vive_orc_'))
            for path in directory.iterdir():
                if path.is_file(): inputs[str(path)] = guarded(path)
            report['products'].append(dict(form=form,bindings=bindings,files={str(p.relative_to(out)):identity(p) for p in directory.iterdir() if p.is_file()}))
            for opt in ('0','2'):
                binary = out/(form+'-O'+opt+'.bin'); owned.append(binary)
                run(form+'-cc-O'+opt,[tools['cc'],'-std=c11','-O'+opt,'-Werror=incompatible-pointer-types','-Werror=implicit-function-declaration','-I',CORE/'runtime','-I',directory,*(['-include',header] if form == 'pointer' else []),directory/'vive_orc_probe.c',caller,'-o',binary])
                rows = [json.loads(line) for line in run(form+'-native-O'+opt,[binary]).stdout.splitlines()]
                expected = [dict(id=c['id'],ok=c['expected'][form+'_root']['ok'],words=c['expected'][form+'_root']['words']) for c in physical]
                require(rows == expected,'native status/nonpublication/word oracle differs'); report[form].append(dict(opt=opt,rows=rows,binary=identity(binary)))
        after = helper.decode(source,json.loads(run('witness-snapshot-after',[tools['declarations'],'--snapshot',source]).stdout))
        require(after.revision == snapshot.revision and after.sources == snapshot.sources and after.interface == snapshot.interface,'provider closure changed')
        guard(); report.update(inputs_after={n:identity(Path(n)) for n in inputs},tools_after={n:identity(p) for n,p in tools.items()},lean_artifacts_after={n:identity(v['artifact']) for n,v in modules.items()})
        require(all(report['inputs_after'][n]['sha256'] == v['sha256'] for n,v in inputs.items()) and all(report['tools_after'][n]['sha256'] == v['sha256'] for n,v in before.items()) and all(report['lean_artifacts_after'][n]['sha256'] == v['sha256'] for n,v in artifacts.items()),'closing byte guard')
        report.update(status='passed',counts=dict(core_reference=3,pointer=6,value_root=6,static_refusals=1)); exit_code = 0
    except Exception as error: report.update(status='failed',failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
            if elf:
                row = dict(path=str(path),**identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out/'actual.exit').write_text(str(exit_code)+'\n')
    print('Handwritten owning Result Core seam: '+report['status']); return exit_code


if __name__ == '__main__': raise SystemExit(main())
