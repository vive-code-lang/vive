#!/usr/bin/env python3
"""Later scalar-copy holdouts through actual Core admission/reference/native C."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
TESTS = ROOT / 'surface/tests'
sys.path.insert(0, str(TESTS))
from parameters.replay import wanted
from propagation.transport import caller


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='clang')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    cc = shutil.which(args.cc)
    lake = shutil.which(args.lake)
    report = dict(status='running', passed=False, source_freeze_commit='32516c0',
                  provenance='Postimplementation holdouts with independent literal expectations',
                  observations=[], core_witness=[], controls=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        tmp = args.report.with_suffix('.tmp')
        tmp.write_text(json.dumps(report, indent=2) + '\n'); tmp.replace(args.report)

    def run(label, argv, code=0):
        p = subprocess.run(list(map(str, argv)), cwd=CORE, env=env,
                           capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(p.stdout)
        (out / (label + '.stderr')).write_text(p.stderr)
        if p.returncode != code:
            raise RuntimeError(f'{label}: exit {p.returncode}, expected {code}: {p.stderr[-1600:]}')
        return p

    def rows(result):
        return [json.loads(line) for line in result.stdout.splitlines()]

    def native(label, path, entry, arity, width, flags):
        c, adapter, binary = out / (label + '.c'), out / (label + '-caller.c'), out / (label + '.bin')
        c.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                                           path, entry, 'vive_outcome']).stdout)
        adapter.write_text(caller(arity, width))
        run(label + '-cc', [cc, '-std=c11', *flags, '-I', CORE / 'runtime', c, adapter, '-o', binary])
        return binary

    save()
    try:
        if not cc or not lake:
            raise RuntimeError('Pinned Lake and a C compiler are required')
        lake = str(Path(lake).absolute())
        env = {**os.environ, 'PATH': str(Path(lake).parent) + os.pathsep + os.environ['PATH']}
        git_base = run('git', ['git', 'rev-parse', 'HEAD']).stdout.strip()
        build_base = run('build-base', ['git', 'rev-parse', args.core_tools_built_from + '^{commit}']).stdout.strip()
        # This confirms source compatibility with the supplied build record;
        # it is deliberately not a binary/tool attestation.
        run('core-source-diff', ['git', 'diff', '--exit-code', build_base, '--',
                               'Vive', 'lakefile.toml', 'lean-toolchain', 'runtime'])
        report.update(git_base=git_base, core_tools_built_from=build_base,
                      compiler=run('cc-version', [cc, '--version']).stdout.splitlines()[0])
        corpus = json.loads((HERE / 'cases.json').read_text())
        profiles = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized':
                    ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        library = HERE / 'library.vive'
        run('library-check', [CORE / '.lake/build/bin/vive', 'check', library])
        for strategy in ('inline', 'shared'):
            for entry, (arity, width) in corpus['dimensions'].items():
                label = strategy + '-' + entry
                selected = [c for c in corpus['cases'] if c['entry'] == entry]
                inputs = [','.join(map(str, c['inputs'])) for c in selected]
                expected = [wanted(c) for c in selected]
                path = out / (label + '.vive')
                run(label + '-surface', [ROOT / 'surface/vive', 'emit-core-export', HERE / 'program.vive',
                    '--core-library', library, '--lake', lake, '--entry', entry, '--calls', strategy,
                    '--output', path])
                run(label + '-admission', [CORE / '.lake/build/bin/vive', 'check', path])
                reference = rows(run(label + '-reference', [lake, 'env', 'lean', '--run',
                    TESTS / 'results/Reference.lean', path, 'surface_export', *inputs]))
                assert reference == expected, (label, reference, expected)
                record = dict(strategy=strategy, entry=entry, reference=reference, native={})
                for profile, flags in profiles.items():
                    binary = native(label + '-' + profile, path, 'surface_export', arity, width, flags)
                    observed = rows(run(label + '-' + profile, [binary, *inputs]))
                    assert observed == expected, (label, profile, observed, expected)
                    record['native'][profile] = observed
                report['observations'].append(record); save()
        # A direct Core call must expose its writes on both ordinary exits.
        expected = [wanted(c) for c in corpus['core_writeback_witness']]
        inputs = [','.join(map(str, c['inputs'])) for c in corpus['core_writeback_witness']]
        observed = rows(run('witness-reference', [lake, 'env', 'lean', '--run',
            TESTS / 'results/Reference.lean', library, 'witness', *inputs]))
        assert observed == expected, ('Core writeback', observed, expected)
        report['core_witness'] = dict(reference=observed, native={})
        for profile, flags in profiles.items():
            binary = native('witness-' + profile, library, 'witness', 2, 3, flags)
            observed = rows(run('witness-' + profile, [binary, *inputs]))
            assert observed == expected, ('Core writeback', profile, observed, expected)
            report['core_witness']['native'][profile] = observed
        # Keep this mutation syntactically valid: pass the caller local instead
        # of its argument snapshot. Admission alone cannot detect this bug.
        text = (out / 'inline-exits.vive').read_text()
        call = re.search(r'call rewrite (\w+) (\w+) (\w+) ->', text)
        assert call
        first = call[1]
        original = re.findall(r'^\s*set ' + first + r' (\w+)\s*$', text[:call.start()], re.M)[-1]
        changed = out / 'bypass-copy.vive'
        changed.write_text(text.replace(call[0], f'call rewrite {original} {call[2]} {call[3]} ->', 1))
        run('bypass-admission', [CORE / '.lake/build/bin/vive', 'check', changed])
        binary = native('bypass', changed, 'surface_export', 2, 3, ['-O2'])
        observed = rows(run('bypass', [binary, '1,0', '1,1']))
        correct = [wanted(c) for c in corpus['cases'] if c['entry'] == 'exits' and c['inputs'] in ([1,0], [1,1])]
        assert [r['words'] for r in observed] == [[0,2,3], [1,2,3]]
        assert all(a != b for a,b in zip(observed, correct))
        report['controls'].append(dict(id='bypass-scalar-snapshot', admitted=True, detected=True, observed=observed))
        text = (out / 'inline-repeated.vive').read_text()
        call = re.search(r'call pair (\w+) (\w+) (\w+) ->', text)
        assert call and call[1] != call[2]
        changed = out / 'alias-writing-inputs.vive'
        changed.write_text(text.replace(call[0], f'call pair {call[1]} {call[1]} {call[3]} ->', 1))
        refusal = run('alias-admission', [CORE / '.lake/build/bin/vive', 'check', changed], 1)
        assert 'requires a verified read-only scalar parameter' in refusal.stderr, refusal.stderr
        assert "'pair.left' may write back" in refusal.stderr, refusal.stderr
        report['controls'].append(dict(id='alias-writing-inputs', rejected=True, diagnostic=refusal.stderr.strip().replace(str(out), '$ARTIFACTS')))
        report.update(status='passed', passed=True,
                      reference_count=sum(len(r['reference']) for r in report['observations']),
                      native_count=sum(len(v) for r in report['observations'] for v in r['native'].values()),
                      limitations=['Existing scalar by-value semantics only; no borrowed-reference or owner admission claim.',
                          'Direct Core witness, later Surface holdouts and mutations are separate finite observations.',
                          'Supplied Core build revision plus source comparison is not binary attestation; C compiler remains trusted.'])
    except Exception as error:
        report.update(status='failed', error=str(error)); save(); print('FAIL:', error); return 1
    save(); print(f"PASS: {report['reference_count']} Surface reference / {report['native_count']} native; Core witness and two controls")
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
