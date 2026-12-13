#!/usr/bin/env python3
"""Run the frozen module inputs through Reference and the original C observers."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
BIN = CORE / '.lake/build/bin'
PROFILES = {
    'O0': ['-O0'], 'O2': ['-O2'],
    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer'],
}
FREEZES = {'base': 'b5cb22cf', 'edited': 'b9557713', 'lexical': 'ae4cbf56', 'outcomes': '7e28e146'}


def read(path):
    return json.loads(path.read_text())


def state():
    subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT, check=True)
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


def copy_sources(source, dest):
    dest.mkdir()
    for path in source.parent.glob('*.vive'):
        shutil.copyfile(path, dest / path.name)
    # Every authored observer imports entry.vive. Swap in the alternate root.
    if source.name != 'entry.vive':
        shutil.copyfile(source, dest / 'entry.vive')
    return dest / 'entry.vive'


class Replay:
    def __init__(self, args):
        self.out = args.artifacts.resolve()
        self.out.mkdir(parents=True)
        self.cc = args.cc
        self.report = dict(status='running', passed=False, corpus=args.corpus,
                           freeze_commit=FREEZES[args.corpus], core_tools_built_from=args.core_tools_built_from,
                           reference=[], native={}, rejections=[], controls=[])
        self.dimensions = {}

    def run(self, label, argv, code=0, stdin=None):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, input=stdin,
                                text=True, capture_output=True, timeout=180)
        (self.out / (label+'.stdout')).write_text(result.stdout)
        (self.out / (label+'.stderr')).write_text(result.stderr)
        if result.returncode != code or ('-sanitized-' in label and not label.endswith('-cc') and result.stderr):
            raise RuntimeError(f'{label}: exit {result.returncode}: {(result.stderr or result.stdout)[-1800:]}')
        return result

    def editor(self, label, action, source, *options, stale=False):
        argv = [sys.executable, ROOT/'surface/tools/edit.py', action, source, '--entry', 'run', *options]
        result = self.run(label, argv, 2 if stale else 0)
        return json.loads(result.stderr if stale else result.stdout)

    def edit(self, source, replacement):
        root = copy_sources(source, self.out/'edited')
        body = self.out/'replacement.txt'
        body.write_text(replacement)
        before = self.editor('inspect-before', 'inspect', root)
        applied = self.editor('edit', 'apply', root, '--expect', before['revision'], '--body-file', body)
        after = self.editor('inspect-after', 'inspect', root)
        assert applied['status'] == 'applied' and applied['revision'] == after['revision'] != before['revision']
        assert after['body'] == replacement and after['revision_scope'] == 'complete-module-source-graph'
        for dependency in source.parent.glob('*.vive'):
            if dependency != source:
                assert (root.parent / dependency.name).read_bytes() == dependency.read_bytes()
        self.report['edit'] = dict(before=before, applied=applied, after=after, dependencies_unchanged=True)
        return root

    def reject(self, source, cases):
        for case in cases:
            fields = dict(operation='check', path=str(source), source=case['source'], files=case['files'])
            raw = self.run(case['id'], [ROOT/'vive', 'request'], 2, json.dumps(fields)).stdout
            diagnostic = json.loads(raw)['error']['diagnostic']
            assert diagnostic['code'] == case['diagnostic'] and case['mentions'] in diagnostic['message'], diagnostic
            assert Path(diagnostic['source']).name == case['at'], diagnostic
            self.report['rejections'].append(dict(id=case['id'], diagnostic=diagnostic))

    def reference(self, label, path, cases):
        inputs = [json.dumps([c['entry'], *map(str, c['inputs'])]) for c in cases]
        result = self.run(label+'-ref', [BIN/'referenceCases', 'calls', path], stdin='\n'.join(inputs))
        rows = []
        for case, line in zip(cases, result.stdout.splitlines(), strict=True):
            actual = json.loads(line)
            words = case['expected']['words']
            if case['expected']['status'] == 'returned':
                wanted = dict(status='ok', result=words[0] if len(words) == 1 else words)
            else:
                wanted = dict(status='err', result=None)
            assert actual == wanted, (case['id'], actual, wanted)
            rows.append(dict(variant=label, id=case['id'], observed=actual))
        return rows

    def native(self, label, path, cases, profiles):
        entry = cases[0]['entry']
        observer, symbol = HERE/'observer.c', 'vive_module'
        if self.dimensions:
            from propagation.transport import caller
            observer, symbol = self.out/(label+'-caller.c'), 'vive_outcome'
            observer.write_text(caller(1, self.dimensions[entry]))
        source = self.out/(label+'.c')
        source.write_text(self.run(label+'-export', [BIN/'nativeC', 'export', path, entry, symbol]).stdout)
        runs = {}
        for profile in profiles:
            name = label+'-'+profile
            binary = self.out/(name+'.bin')
            self.run(name+'-cc', [self.cc, '-std=c11', *PROFILES[profile], '-I', CORE/'runtime',
                                  source, observer, '-o', binary])
            rows = []
            for c in cases:
                actual = json.loads(self.run(name+'-'+c['id'], [binary, *c['inputs']]).stdout)
                wanted = c['expected']
                if self.dimensions:
                    wanted = dict(inputs=c['inputs'], ok=wanted['status']=='returned', words=wanted['words'], fault=None)
                assert actual == wanted, (c['id'], actual, wanted)
                rows.append(dict(id=c['id'], observed=actual))
            runs[name] = rows
        return runs

    def mutate(self, source, control, case, stale):
        changed = copy_sources(source, self.out/'changed')
        if stale:
            before = self.editor('dependency-inspect', 'inspect', changed)
        path = changed.with_name(control['file'])
        old, new = control['replace']
        text = path.read_text()
        assert text.count(old) == 1
        path.write_text(text.replace(old, new))
        def api(label, entry):
            return json.loads(self.run(label, [ROOT/'vive', 'api', entry, '--entry', case['entry']]).stdout)
        assert api('original-api', source) == api('changed-api', changed)
        if stale:
            rejected = self.editor('stale-edit', 'apply', changed, '--expect', before['revision'],
                                   '--body-file', self.out/'replacement.txt', stale=True)
            assert rejected['code'] == stale and changed.read_bytes() == source.read_bytes()
            self.report['stale_edit'] = dict(rejected=rejected, root_unchanged=True)
        expected = dict(status='returned', words=control['words'])
        assert expected != case['expected']
        probe = [dict(case, expected=expected)]
        path = changed.with_name('observe.vive')
        modeled = self.reference('changed', path, probe)[0]['observed']
        native = self.native('changed', path, probe, ['O2'])['changed-O2'][0]['observed']
        self.report['controls'].append(dict(id=control['id'], admitted=True, detected=True,
                                            public_contract_unchanged=True, reference=modeled, native=native))

    def execute(self, mode):
        report = self.report
        report.update(git_base=state(), compiler=self.run('cc', [self.cc, '--version']).stdout.splitlines()[0])
        directory = HERE if mode in ('base', 'edited') else HERE/mode
        source = (HERE/'fixtures' if directory == HERE else directory) / 'entry.vive'
        corpus = read(directory/('edited-cases.json' if mode == 'edited' else 'cases.json'))
        cases = corpus['cases']
        lookup = read(directory/'lookup.json')
        if mode == 'outcomes':
            holdouts = read(directory/'binding-holdouts.json')
            cases += holdouts['cases']
            self.dimensions = corpus['dimensions'] | holdouts['dimensions']
            report['holdout_freeze_commit'] = '53c5372d'
        if mode == 'edited':
            source = self.edit(source, lookup['replacement'])
        self.reject(source, lookup['cases'])
        for variant in corpus.get('root_variants', ['entry.vive']):
            label = Path(variant).stem
            root = source if variant == source.name else copy_sources(source.with_name(variant), self.out/label)
            path = root.with_name('observe.vive')
            report['reference'].extend(self.reference(label, path, cases))
            for entry in dict.fromkeys(c['entry'] for c in cases):
                selected = [c for c in cases if c['entry'] == entry]
                report['native'].update(self.native(label+'-'+entry, path, selected, PROFILES))
        control = lookup['mutation']
        case = next(c for c in cases if c['id'] == control['case'])
        self.mutate(source, control, case, corpus.get('dependency_edit', {}).get('stale_edit'))
        assert state() == report['git_base'], 'source changed during replay'
        report.update(status='passed', passed=True, case_count=len(cases))
        print(f"PASS {mode}, {len(report['reference'])} Reference / {sum(map(len, report['native'].values()))} native, "
              f"{len(report['rejections'])} refusals and one admitted mutation")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--edited', action='store_const', dest='corpus', const='edited')
    mode.add_argument('--corpus', choices=('lexical', 'outcomes'))
    parser.set_defaults(corpus='base')
    args = parser.parse_args()
    sys.path.insert(0, str(HERE.parent))
    replay = Replay(args)
    try:
        replay.execute(args.corpus)
    except Exception as exc:
        replay.report.update(status='failed', error=str(exc))
        print('FAIL', exc)
        return 1
    finally:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(replay.report, indent=2)+'\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
