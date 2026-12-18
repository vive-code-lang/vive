#!/usr/bin/env python3
"""Replay the independent stored-result histories through Reference and native code."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import oracle
from transport import caller

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'


def observed(case):
    result = case['expected']
    return {'inputs': case['inputs'], 'ok': result['status'] == 'returned',
            'words': result.get('words', []), 'fault': None}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    p.add_argument('--lake', required=True)
    p.add_argument('--cc', default='clang')
    args = p.parse_args()
    report = dict(status='running', passed=False, oracle_freeze_commit='ec887f4',
                  fixture_correction_commit='23c8596', generated_from_surface=True, runs=[])
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    save()
    try:
        out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
        cc, lake = shutil.which(args.cc), shutil.which(args.lake)
        if not cc or not lake:
            raise RuntimeError('Pinned Lake and a C compiler are required')
        cc, lake = str(Path(cc).absolute()), str(Path(lake).absolute())
        env = dict(os.environ, VIVE_LIBRARY_ROOT=str(ROOT),
                   PATH=str(Path(lake).parent) + os.pathsep + os.environ.get('PATH', ''))

        def run(label, argv):
            result = subprocess.run([str(x) for x in argv], cwd=CORE, env=env,
                                    capture_output=True, text=True, timeout=180)
            (out / (label + '.stdout')).write_text(result.stdout)
            (out / (label + '.stderr')).write_text(result.stderr)
            if result.returncode:
                raise RuntimeError(f'{label}: exit {result.returncode}: {result.stderr[-2000:]}')
            return result.stdout

        def emit(label, source, entry):
            # The frozen C transport accepts three words and publishes a tag
            # and payload. Decode those inputs before invoking the typed entry.
            path = json.dumps(os.path.relpath(source, out))
            params = "" if entry == "typed" else "ok:word, n:word, e:word"
            values = "" if entry == "typed" else "Flag(ok) != 0, api.N(n), api.Code(e)"
            generated = out / (label + ".vive")
            generated.write_text(f"""import {path} as api
domain Flag = 0..=1
pub fn surface_export({params}) -> tag payload:word
  match api.{entry}({values})
    Ok(value) => return 0, word(value)
    Err(error) => return 1, word(error)
""")
            return generated

        def native(label, generated, arity, flags):
            source, adapter, binary = out / (label + '.c'), out / (label + '-caller.c'), out / label
            source.write_text(run(label + '-export', [CORE / '.lake/build/bin/nativeC',
                              'export', generated, 'surface_export', 'vive_outcome']))
            adapter.write_text(caller(arity, 2))
            run(label + '-compile', [cc, '-std=c11', *flags, '-I', CORE / 'runtime',
                                    source, adapter, '-o', binary])
            return binary

        report.update(git_base=run('git', ['git', 'rev-parse', 'HEAD']).strip(),
                      compiler=run('compiler', [cc, '--version']).splitlines()[0],
                      lake=run('lake', [lake, '--version']).strip())
        cases, source = oracle.corpus(), HERE / 'program.vive'
        report['cases'] = cases
        profiles = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized':
                    ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}
        report['profiles'] = profiles
        for entry in oracle.ENTRIES:
            label = entry
            selected = [c for c in cases if c['entry'] == entry]
            inputs = [','.join(map(str, c['inputs'])) or '-' for c in selected]
            wanted = [observed(c) for c in selected]
            generated = emit(label, source, entry)
            actual = [json.loads(line) for line in run(label + '-reference', [lake,
                'env', 'lean', '--run', HERE.parent / 'results/Reference.lean',
                generated, 'surface_export', *inputs]).splitlines()]
            assert actual == wanted, (label, 'reference', actual, wanted)
            for profile, flags in profiles.items():
                binary = native(label + '-' + profile, generated, len(selected[0]['inputs']), flags)
                actual = [json.loads(line) for line in run(label + '-' + profile + '-run', [binary, *inputs]).splitlines()]
                assert actual == wanted, (label, profile, actual, wanted)
            report['runs'].append(dict(entry=entry, cases=len(selected), passed=['reference', *profiles]))
            save()

        # Both changes still admit. The original expectations must distinguish
        # a wrong tag on failure from a different value on success.
        for name, original, changed, inputs, expected in [
            ("mutation", "err(error) => return Err(error)", "err(error) => return Ok(N(error))", [0, 0, 0], [0, 0]),
            ("source_edit", "ok(x) => return Ok(x)", "ok(x) => return Ok(x + 1)", [1, 3, 0], [0, 4]),
        ]:
            altered = out / (name + "-source.vive")
            altered.write_text(source.read_text().replace(original, changed, 1))
            generated = emit(name, altered, "direct")
            binary = native(name, generated, 3, ["-O2"])
            actual = json.loads(run(name + "-run", [binary, ",".join(map(str, inputs))]))
            baseline = observed(dict(inputs=inputs, expected=oracle.expected("direct", inputs)))
            assert actual["ok"] and actual["words"] == expected and actual != baseline, actual
            report[name] = dict(detected=True, observed=actual)
        sys.path.insert(0, str(HERE.parent))
        from integration import execute_core
        bins = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
        report['standalone'] = []
        for i, case in enumerate(oracle.scalar_corpus()):
            inputs = case['inputs']
            # CLI bool literals use JSON booleans, unlike raw callable word inputs.
            if inputs[0] not in (0, 1) or inputs[1] > 31 or inputs[2] > 7:
                continue  # These are tested at the callable boundary above.
            directory = out / f'scalar-{i}'
            directory.mkdir()
            generated = directory / 'program.vive'
            run(f'scalar-{i}-surface', [sys.executable, ROOT / 'surface/vive', 'emit-core', source,
                '--entry', 'scalar', '--inputs', json.dumps([bool(inputs[0]), *inputs[1:]]), '--output', generated])
            actual, _, _ = execute_core(generated, directory, cc, bins)
            expected = {'status': 'err'} if case['expected'] == oracle.TRAP else case['expected']
            assert all(value == expected for value in actual.values()), (case, actual)
            report['standalone'].append({**case, 'observed': actual}); save()
        report.update(status='passed', passed=True, limitations=[
            'Bounded scalar results exclude implicit error conversion, resource cleanup or cancellation.',
            'Standalone runs cover the 24 admitted argument lists. Four invalid word inputs use callable admission guards.',
            'The word transport reports arithmetic and input refusal without publishing caller outputs.',
            'No token-efficiency, performance, deployment-size or general correctness claim.'])
        save(); print(f"Passed {len(cases)} cases through Reference, O0, O2 and sanitizers, two mutations and {len(report['standalone'])} standalone clients.")
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error, file=sys.stderr); return 1


if __name__ == '__main__':
    raise SystemExit(main())
