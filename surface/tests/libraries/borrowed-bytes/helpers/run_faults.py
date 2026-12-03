#!/usr/bin/env python3
"""Keep helper Fault, preflight refusal and ordinary outcomes distinct."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT/'core'
SYNTAX = HERE.parent/'syntax'
FREEZE = '2525ddf73'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision, build = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from)
    report = dict(status='running', source_revision=revision, core_tools_built_from=build,
        freeze=FREEZE, commands=[], artifacts=[], core_admissions=0,
        reference_observations=0, native_observations=0,
        limits='Six informed ported histories. Reference retains Fault diagnostics; native '
               'Boolean ABI checks return/publication only, not diagnostic or general cleanup parity.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        path = out/'report.tmp'; path.write_text(norm(json.dumps(report, indent=2))+'\n')
        path.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
        require(not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools',
            str(HERE.relative_to(ROOT)), str((SYNTAX/'PositionReference.lean').relative_to(ROOT)),
            str((SYNTAX/'position_observer.c').relative_to(ROOT))), 'guarded sources dirty')

    def run(label, argv, cwd=ROOT):
        result = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, capture_output=True,
            timeout=180, env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        require(result.returncode == 0 and not result.stderr, label+': '+result.stderr[-2000:])
        return result.stdout

    save()
    try:
        unchanged(); require(not git('diff', build, revision, '--', 'core'), 'Core differs from tool build')
        path = HERE/'fault-cases.json'
        require(subprocess.check_output(['git', 'show', FREEZE+':'+path.relative_to(ROOT).as_posix()],
            cwd=ROOT) == path.read_bytes(), 'changed Fault freeze')
        contract = json.loads(path.read_text())
        source, provider = out/'source.vive', out/'provider.vive'
        source.write_text(contract['source']); provider.write_text(contract['provider'])
        run('provider-admission', [CORE/'.lake/build/bin/vive', 'check', provider])
        common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
        run('source-check', [sys.executable, ROOT/'surface/vive', 'check', source, *common])
        for entry in ('run', 'ignore'):
            rows = [r for r in contract['observations'] if r['entry'] == entry]
            outputs = 1 if entry == 'ignore' else 2
            for strategy in ('inline', 'shared'):
                label = entry+'-'+strategy; directory = out/label; directory.mkdir()
                program, cases = directory/'program.vive', directory/'cases.json'
                run(label+'-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', source,
                    '--entry', entry, '--calls', strategy, '--output', program, *common])
                run(label+'-admit', [CORE/'.lake/build/bin/vive', 'check', program]); report['core_admissions'] += 1
                cases.write_text(json.dumps([dict(id=r['id'], bytes=list(bytes.fromhex(r['hex'])),
                    **{k: r[k] for k in ('inputs', 'ok', 'words', 'fault')}) for r in rows])+'\n')
                actual = json.loads(run(label+'-reference', [lake, 'env', 'lean', '--run',
                    SYNTAX/'PositionReference.lean', program, 'surface_export', cases], cwd=CORE))
                sites = actual['fault_sites']
                require(len(sites) == 1 and sites[0]['source_procedure'] == 'probe' and
                        sites[0]['location'] == str(provider)+':4' and bool(sites[0]['procedure']), 'wrong Fault anchor')
                expected = []
                for row in rows:
                    fault = row['fault']
                    if fault:
                        require(fault == dict(procedure='probe', line=4), 'unreviewed Fault oracle')
                    message = f"{provider}:{fault['line']}: fault in procedure '{fault['procedure']}'" if fault else None
                    expected.append(dict(id=row['id'], ok=row['ok'], words=row['words'],
                                         fault=message, unchanged_memory=True, allocations=0))
                require(actual == dict(cases=len(rows), fault_sites=sites, observations=expected), 'Fault Reference mismatch')
                report['reference_observations'] += len(rows)
                generated = run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export',
                    program, 'surface_export', 'vive_position'])
                path = directory/'generated.c'; path.write_text(generated)
                native = []
                for mode, flags in MODES.items():
                    binary = directory/(mode+'.bin')
                    run(label+'-'+mode+'-build', ['clang-18', '-std=c11', *flags, '-DOUTPUT_WORDS='+str(outputs),
                        '-I', CORE/'runtime', path, SYNTAX/'position_observer.c', '-o', binary])
                    for placement in ('left', 'right'):
                        for row in rows:
                            answer = json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'],
                                [binary, row['hex'], *row['inputs'], placement]))
                            require(answer == dict(ok=row['ok'], words=row['words'], trace=[]), 'native publication mismatch')
                            native.append(dict(mode=mode, placement=placement, case=row['id'], observed=answer))
                            report['native_observations'] += 1
                report['artifacts'].append(dict(subject=label, core=program.read_text(), reference=actual, native=native))
                unchanged(); save()
        report['status'] = 'passed'; save()
        print('PASS:', report['reference_observations'], 'Fault/reference and', report['native_observations'], 'native publication observations')
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); print('FAIL:', error, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
