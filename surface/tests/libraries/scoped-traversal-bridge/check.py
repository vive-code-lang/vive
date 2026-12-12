"""Replay a checked traversal over a compiled Surface callback on Linux."""
import argparse
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def expected(case):
    if 'input' in case:
        return case['input'], case['after'], case['words']
    indices = range(case['length'])
    before = [i % 97 for i in indices]
    after = [(i % 97) + (i % 16) + 1 for i in indices]
    words = [[0, value] for value in after]
    for row in case.get('overrides', []):
        index = row['index']
        before[index], after[index], words[index] = row['before'], row['after'], row['words']
    return before, after, words


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tools-core', type=Path, required=True, help='Core directory with prebuilt tools')
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--index-control', action='store_true',
                        help='observe the checked visitor argument independently of the stored byte')
    args = parser.parse_args()
    tools_core, lake, out = (path.resolve() for path in (args.tools_core, args.lake, args.output))
    out.mkdir(parents=True)
    report = dict(status='running', commands=[], controls={}, reference=[], native=[])

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def run(label, command, *, cwd=ROOT, exit_code=0, stdin=None):
        argv = list(map(str, command))
        result = subprocess.run(argv, cwd=cwd, text=True, input=stdin, capture_output=True, timeout=60)
        (out / (label+'.stdout')).write_text(result.stdout)
        (out / (label+'.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=argv, exit=result.returncode, expected_exit=exit_code))
        require(result.returncode == exit_code, f'{label} exited {result.returncode}, expected {exit_code}')
        return result

    def reference_rows(case):
        before, after, words = expected(case)
        indices = range(len(before)) if 'input' in case else [row['index'] for row in case['overrides']]
        for index in indices:
            ident = f'{case["id"]}-{index}'
            yield (dict(id=ident, bytes=[before[index]], inputs=[index], mutable=True),
                   dict(id=ident, bytes=[after[index]], words=words[index], ok=True, fault=None, elements_held=0))

    try:
        require(sys.platform.startswith('linux'), 'Linux launch observer required')
        packet = json.loads((HERE/'CASES.json').read_text())
        holdout = json.loads((HERE/'HOLDOUT.json').read_text())
        cases = [*packet['cases'], holdout]
        source = HERE/'visitor.vive'
        if args.index_control:
            source = HERE/'index-visitor.vive'
            cases = [c for c in packet['cases'] if c['id'] != 'visitor-refusal-then-complete']
            report['profile'] = 'private-bridge-index-control'
        cpus = sorted(os.sched_getaffinity(0))[:packet['host_workers']]
        require(len(cpus) == packet['host_workers'], 'the frozen launch matrix needs four available CPUs')
        binaries = tools_core / '.lake/build/bin'
        tools = {name:binaries/name for name in ('surfaceCompiler', 'vive', 'nativeC', 'declarations')}
        plan = tools_core / '.lake/build/lib/lean/Vive/ScopedTraversal.olean'
        provider = ROOT / 'surface/tests/libraries/mutable-bytes/provider.vive'
        emitter = CORE / 'bench/defradb-slices/Emit.lean'
        actor = CORE / 'bench/defradb-slices/spawn_refusal.c'
        reference = ROOT / 'surface/tests/libraries/byte-stores/Reference.lean'
        inputs = [Path(__file__).resolve(), source, HERE/'CASES.json', HERE/'HOLDOUT.json', HERE/'host.rs',
                  provider, emitter, actor, reference, CORE/'Vive/ScopedTraversal.lean', plan, lake,
                  *sorted((CORE/'runtime').glob('*.h')), *tools.values()]
        report['input_sha256'] = {str(path):digest(path) for path in inputs}
        report['revision'] = run('revision', ['git','rev-parse','HEAD']).stdout.strip()
        report['tool_checkout'] = run('tool-checkout', ['git','rev-parse','HEAD'], cwd=tools_core).stdout.strip()
        run('lake-version', [lake,'--version'])
        run('rust-version', ['rustc','--version'])
        run('cc-version', [args.cc,'--version'])
        generated = run('render', [lake,'env','lean','--run',emitter], cwd=tools_core)
        (out/'generated.rs').write_text(generated.stdout)
        (out/'host.rs').write_bytes((HERE/'host.rs').read_bytes())
        if args.index_control:
            host = (out/'host.rs').read_text()
            actual = '1, index as u64, &mut tag'
            require(host.count(actual) == 1, 'visitor argument selector changed')
            (out/'zero_index.rs').write_text(host.replace(actual, '1, 0, &mut tag'))
        readonly = out/'Readonly.lean'
        readonly.write_text('import Vive.ScopedTraversal\n#eval (Vive.ScopedTraversal.check .read).isSome\n')
        observed = run('readonly-plan', [lake,'env','lean',readonly], cwd=tools_core).stdout.strip()
        require(observed == packet['static_controls']['plan_readonly'], 'readonly Plan observation differs')
        report['controls']['plan_readonly'] = observed
        for name in ('readonly', 'overlap', 'escape'):
            result = run('rust-'+name, ['rustc','--edition=2021','--emit=metadata',
                         '--cfg',name+'_control','--error-format=json','host.rs'], cwd=out, exit_code=1)
            codes = {row['code']['code'] for line in result.stderr.splitlines()
                     if (row := json.loads(line)).get('code')}
            require(codes == {packet['static_controls']['rust_'+name]}, f'{name} diagnostic differs')
            report['controls']['rust_'+name] = sorted(codes)
        run('actor', [args.cc,'-std=c11','-c',actor,'-o',out/'actor.o'])
        run('actor-archive', ['ar','rcs',out/'librefusal.a',out/'actor.o'])
        options = ['--core-library',provider,'--core-query','compiled','--lake',lake]
        run('source-check', [tools['surfaceCompiler'],'check',source,*options], cwd=tools_core)
        readonly_source = out/'readonly-source.vive'
        original = source.read_text()
        require(original.count('pub visit(edit cell:') == 1, 'readonly source selector changed')
        readonly_source.write_text(original.replace('pub visit(edit cell:', 'pub visit(view cell:', 1))
        refused = run('readonly-source', [tools['surfaceCompiler'],'check',readonly_source,*options],
                      cwd=tools_core, exit_code=2)
        code = json.loads(refused.stderr)['diagnostic']['code']
        require(code == 'S_VIEW', 'readonly Source diagnostic differs')
        report['controls']['source_readonly'] = code
        if args.index_control:
            direct = [(dict(id=str(i), bytes=[17], inputs=[i], mutable=True),
                       dict(id=str(i), bytes=[42], words=[0,i], ok=True, fault=None, elements_held=0))
                      for i in (0, 1, 16, 4097, 4098, 8194, 2**64-1)]
        else:
            direct = [row for case in cases if 'input' in case or 'overrides' in case for row in reference_rows(case)]
        tape = out/'reference-input.json'
        tape.write_text(json.dumps([offered for offered, _ in direct]))
        for mode in ('inline', 'shared'):
            core = out/(mode+'.vive')
            run(mode+'-emit', [tools['surfaceCompiler'],'emit-core-export',source,'--entry','visit',
                 '--export-name','visit','--calls',mode,*options,'--output',core], cwd=tools_core)
            run(mode+'-check', [tools['vive'],'check',core])
            values = json.loads(run(mode+'-reference', [lake,'env','lean','--run',reference,core,'visit',tape],
                                    cwd=tools_core).stdout)
            keys = ('id','bytes','words','ok','fault','elements_held')
            require([{k:v[k] for k in keys} for v in values] == [v for _,v in direct], 'Reference callback differs')
            report['reference'].append(dict(mode=mode, callbacks=len(values)))
            native = run(mode+'-export', [tools['nativeC'],'export',core,'visit','vive_traversal_visit'])
            require(re.search(r'^bool vive_traversal_visit\(uint8_t \*\w+, size_t \w+, uint64_t \w+, '
                              r'uint64_t \*\w+, uint64_t \*\w+\) \{$', native.stdout, re.M),
                    'callback ABI differs from the Rust consumer')
            unit = out/(mode+'.c')
            unit.write_text(native.stdout)
            obj = out/(mode+'.o')
            run(mode+'-cc', [args.cc,'-std=c11','-O2','-I',CORE/'runtime','-c',unit,'-o',obj])
            bin_path = out/(mode+'.bin')
            link = [f'-Lnative={out}','-lstatic:+whole-archive=refusal',f'-Clink-arg={obj}',
                    '-Clink-arg=-Wl,--wrap=pthread_create']
            run(mode+'-rustc', ['rustc','--edition=2021','-O','host.rs','-o',bin_path,*link], cwd=out)
            if args.index_control:
                mutant = out/(mode+'-zero.bin')
                run(mode+'-rustc-zero', ['rustc','--edition=2021','-O','zero_index.rs','-o',mutant,*link], cwd=out)
            for case in cases:
                if args.index_control:
                    before = case['input'] if 'input' in case else [i % 97 for i in range(case['length'])]
                    after, words = [42]*len(before), [[0,i] for i in range(len(before))]
                else:
                    before, after, words = expected(case)
                offered = packet['prefix'] + before + packet['suffix']
                result = run(mode+'-'+case['id'], ['taskset','-c',','.join(map(str,cpus)),bin_path,case['budget']],
                             stdin=' '.join(map(str,offered)))
                observed = [list(map(int,line.split())) for line in result.stdout.splitlines()]
                events = [packet['host_workers'],case['attempts'],case['started']]
                rows = [[v,0,0,0,0,0] for v in packet['prefix']]
                rows += [[v,1,i,1,*words[i]] for i,v in enumerate(after)]
                rows += [[v,0,0,0,0,0] for v in packet['suffix']]
                require(observed == [events,*rows], f'{mode}/{case["id"]}: visit, custody or launch observation differs')
                report['native'].append(dict(mode=mode, case=case['id'], callbacks=len(before), launches=events))
                if args.index_control and len(before) > 1:
                    changed = run(mode+'-zero-'+case['id'],
                                  ['taskset','-c',','.join(map(str,cpus)),mutant,case['budget']],
                                  stdin=' '.join(map(str,offered)))
                    wrong = [list(map(int,line.split())) for line in changed.stdout.splitlines()]
                    # Change only the checked visitor's result word; all host-recorded indices,
                    # stores, visit counts, canaries and launch outcomes must still match.
                    zeros = [events, *[r[:-1]+[0] for r in rows]]
                    require(wrong == zeros and wrong != observed, 'wrong-index fault not isolated')
                    report['native'][-1]['zero_argument_mismatches'] = len(before)-1
        require(all(digest(path) == report['input_sha256'][str(path)] for path in inputs),
                'a checked input or tool changed during replay')
        report['status'] = 'passed'
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        report.update(status='failed', failure=str(error))
    finally:
        save()
    print(report['status'], len(report['commands']), len(report['reference']), len(report['native']))
    return 0 if report['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
