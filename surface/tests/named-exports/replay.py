#!/usr/bin/env python3
"""Qualify independently generated callable modules against frozen behavior."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(HERE.parent / 'propagation'))
from transport import caller

HELPERS = json.loads((HERE / 'cases.json').read_text())
APPLICATION = json.loads((HERE / 'application-cases.json').read_text())
SOURCES = {
    'left': (HERE / 'left.vive', 'left'),
    'right': (HERE / 'right.vive', 'right'),
    'array': (ROOT / 'ports/defradb/surface/array_compatible.vive', 'array_compatible'),
    'stream': (ROOT / 'ports/defradb/surface/doc_stream_action.vive', 'doc_stream_action'),
}
PROFILES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']}


def observed(case):
    return dict(inputs=case['inputs'], ok=case['expected']['status'] == 'returned',
                words=case['expected']['words'], fault=None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'):
        parser.add_argument('--' + name, required=True)
    for name in ('artifacts', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    if not cc: raise RuntimeError('Native compiler required; no skipped pass')
    env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ['PATH']}
    report = dict(status='running', oracle_freeze='02b0ca13', implementation='8dc7a6b0',
                  core_tools_built_from=args.core_tools_built_from,
                  reference={}, native={}, refusals=[], controls=[], commands=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temp = args.report.with_suffix('.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    def run(label, argv, code=0, cwd=CORE):
        result = subprocess.run(list(map(str, argv)), cwd=cwd, env=env,
                                text=True, capture_output=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()), stderr_bytes=len(result.stderr.encode())))
        save()
        if result.returncode != code:
            raise RuntimeError(label + ': ' + str(result.returncode) + ': ' + result.stderr[-1500:])
        return result

    def state():
        assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
        return {key: subprocess.check_output(['git', 'rev-parse', ref], cwd=ROOT, text=True).strip()
                for key, ref in [('commit', 'HEAD'), ('tree', 'HEAD^{tree}') ]}

    def emit(label, source_key, mode, path, name=None):
        source, entry = SOURCES[source_key]
        argv = [ROOT/'surface/vive', 'emit-core-export', source, '--entry', entry,
                '--calls', mode, '--output', path]
        if name is not None: argv += ['--export-name', name]
        run(label + '-emit', argv)

    def reference(label, path, cases):
        inputs = [','.join(map(str, c['inputs'])) for c in cases]
        return [json.loads(line) for line in run(label, [lake, 'env', 'lean', '--run',
            HERE.parent/'results/Reference.lean', path, 'pair', *inputs]).stdout.splitlines()]

    def native(label, path, cases, flags, sanitized=False):
        source, adapter, binary = out/(label+'.c'), out/(label+'-caller.c'), out/label
        source.write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export',
                                              path, 'pair', 'vive_outcome']).stdout)
        # The oracle fixes the ABI: one or seven words in, two words out.
        adapter.write_text(caller(len(cases[0]['inputs']), 2))
        run(label+'-cc', [cc, '-std=c11', *flags, '-I', CORE/'runtime', source, adapter, '-o', binary])
        result = run(label, [binary, *[','.join(map(str, c['inputs'])) for c in cases]])
        if sanitized: assert not result.stderr, 'Sanitizer execution diagnostics'
        return [json.loads(line) for line in result.stdout.splitlines()]

    def admit(label, path):
        run(label+'-admit', [CORE/'.lake/build/bin/vive', 'check', path])

    def refuse(label, path, message):
        result = run(label, [CORE/'.lake/build/bin/vive', 'check', path], code=1)
        assert message in result.stderr and not result.stdout, result
        report['refusals'].append(dict(id=label, diagnostic=result.stderr)); save()

    def execute(label, path, cases):
        admit(label, path)
        wanted = [observed(c) for c in cases]
        actual = reference(label+'-reference', path, cases)
        assert actual == wanted, (label, 'Reference', actual, wanted)
        report['reference'][label] = actual; save()
        for profile, flags in PROFILES.items():
            name = label+'-'+profile
            actual = native(name, path, cases, flags, profile=='sanitized')
            assert actual == wanted, (name, actual, wanted)
            report['native'][name] = actual; save()
        print(label, 'passed', len(cases), 'Reference /', len(cases)*3, 'native', flush=True)

    save()
    try:
        report['source_state_start'] = state()
        run('core-source-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        report['compiler'] = run('cc-version', [cc, '--version']).stdout.splitlines()[0]
        for kind, keys, template, cases in [
                ('helpers', ('left', 'right'), 'pair.vive', HELPERS['cases']),
                ('application', ('array', 'stream'), 'application.vive', APPLICATION['cases'])]:
            for modes in HELPERS['modes']:
                label = kind+'-'+'-'.join(modes); directory = out/label; directory.mkdir()
                for file, key, mode in zip(('left', 'right'), keys, modes):
                    emit(label+'-'+file, key, mode, directory/(file+'.vive'), file+'_entry')
                path = directory/'pair.vive'; shutil.copy(HERE/template, path)
                execute(label, path, cases)
                if kind == 'helpers':
                    wrong = directory/'wrong.vive'
                    wrong.write_text(path.read_text().replace('  return ok\n', '  add b b 1\n  return ok\n'))
                    name = label+'-wrong-result'; admit(name, wrong)
                    case = next(c for c in cases if c['inputs']==[HELPERS['wrong_result_control']['input']])
                    ref = reference(name+'-reference', wrong, [case])[0]
                    actual = native(name+'-native', wrong, [case], ['-O2'])[0]
                    assert ref == actual == dict(inputs=case['inputs'], ok=True,
                        words=HELPERS['wrong_result_control']['wrong_words'], fault=None)
                    assert actual != observed(case)
                    report['controls'].append(dict(id=name, admitted=True, detected=True,
                                                    reference=ref, native=actual)); save()
                    if modes[0] == 'shared':
                        private = directory/'private-access.vive'
                        private.write_text(path.read_text().replace('call left_entry', 'call surface_fn_1'))
                        refuse(label+'-private-access', private, "procedure 'surface_fn_1' is private to its module")
        # Keep duplicate public admission independent of the Surface naming policy.
        for mode in ('inline', 'shared'):
            directory = out/('duplicate-'+mode); directory.mkdir()
            for key in ('left', 'right'):
                emit('duplicate-'+mode+'-'+key, key, mode, directory/(key+'.vive'))
            path = directory/'pair.vive'; shutil.copy(HERE/'pair.vive', path)
            refuse('duplicate-'+mode, path, "duplicate procedure 'surface_export'")
        # A public name matching the usual helper prefix must remain callable.
        directory = out/'helper-prefix'; directory.mkdir()
        emit('prefix-left', 'left', 'shared', directory/'left.vive', 'surface_fn_1')
        emit('prefix-right', 'right', 'shared', directory/'right.vive', 'right_entry')
        path = directory/'pair.vive'
        path.write_text((HERE/'pair.vive').read_text().replace('call left_entry', 'call surface_fn_1'))
        execute('helper-prefix', path, HELPERS['cases'])
        report['source_state_end'] = state()
        assert report['source_state_start'] == report['source_state_end']
        report.update(status='passed', reference_count=sum(map(len, report['reference'].values())),
            native_count=sum(map(len, report['native'].values())), limits=[
                'Finite frozen helper and application behavior; not a compiler or native-refinement proof.',
                'Named callable emission only; source API names and default output remain unchanged.',
                'No general runtime loader, richer host connector or token/performance claim.'])
    except Exception as error:
        report.update(status='failed', error=str(error)); raise
    finally: save()


if __name__ == '__main__': main()
