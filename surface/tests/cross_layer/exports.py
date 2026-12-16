#!/usr/bin/env python3
"""Check direct-word exports against the independent scalar corpus and Rust."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiler_sources import compiler_sources
from oracles import KNOWN, corpus, expected, input_refusal

ROOT = Path(__file__).resolve().parents[3]


def git_provenance(project):
    project = project.resolve()
    record = {'path': str(project), 'git_root': None, 'git_head': None}
    git = shutil.which('git')
    if not git:
        return {**record, 'note': 'git unavailable'}
    top = subprocess.run([git, '-C', str(project), 'rev-parse', '--show-toplevel'],
                         capture_output=True, text=True)
    if top.returncode:
        return {**record, 'note': 'not a Git repository root'}
    if Path(top.stdout.strip()).resolve() != project:
        return {**record, 'note': 'ancestor Git repository ignored'}
    head = subprocess.run([git, '-C', str(project), 'rev-parse', 'HEAD'],
                          capture_output=True, text=True)
    if head.returncode:
        return {**record, 'git_root': str(project), 'note': 'Git HEAD unavailable'}
    return {**record, 'git_root': str(project), 'git_head': head.stdout.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core', type=Path, default=ROOT / 'core')
    parser.add_argument('--core-revision', help='caller-supplied Core revision; not authenticated')
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--opt', choices=['0', '2', 's'], default='2')
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    logs = out / 'logs'; logs.mkdir(exist_ok=True)
    report = {'status': 'running', 'commands': [], 'runtime_object_linked': False,
              'native_optimization': '-O'+args.opt}

    def save():
        temporary = out / 'results.json.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(out / 'results.json')

    def run(label, argv, refusal=None):
        argv = [str(value) for value in argv]
        result = subprocess.run(argv, cwd=out, capture_output=True, timeout=120)
        stdout = logs / (label + '.stdout'); stderr = logs / (label + '.stderr')
        stdout.write_bytes(result.stdout); stderr.write_bytes(result.stderr)
        report['commands'].append({'label': label, 'argv': argv, 'exit': result.returncode,
                                   'stdout': str(stdout), 'stderr': str(stderr)})
        save()
        if refusal:
            assert result.returncode == 1 and refusal in result.stderr.decode(), (label, result)
            return None
        if result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}\n{result.stderr.decode()}')
        return result.stdout

    try:
        core = args.core.resolve()
        report['source_repository'] = git_provenance(ROOT)
        report['compiler_sources'] = compiler_sources(ROOT)
        report['runner_source'] = Path(__file__).resolve().relative_to(ROOT).as_posix()
        report['core_source'] = {'path': str(core), 'repository': git_provenance(core.parent),
                                 'supplied_revision': args.core_revision,
                                 'supplied_revision_authenticated': False}
        native = core / '.lake/build/bin/nativeC'
        if not native.is_file():
            raise RuntimeError(f'Core nativeC is missing: {native}')
        cc = shutil.which(args.cc)
        rustc = shutil.which(os.environ.get('RUSTC', 'rustc'))
        ar = shutil.which(os.environ.get('AR', 'ar'))
        if not cc or not rustc or not ar:
            raise RuntimeError('C compiler, rustc and ar are required; no stage may be skipped')
        report.update(core=str(core), nativeC=str(native), cc=cc, rustc=rustc)
        run('cc-version', [cc, '--version'])
        run('rustc-version', [rustc, '--version'])
        for entry, inputs, answer in KNOWN:
            assert expected(entry, inputs) == answer
        cases = corpus()
        cases += [
            {'id': 'export-zero-success', 'entry': 'zero_success', 'inputs': [],
             'expected': {'status': 'ok', 'value': 3}},
            {'id': 'export-zero-trap', 'entry': 'zero_trap', 'inputs': [],
             'expected': {'status': 'trap'}},
        ]
        entries = sorted({case['entry'] for case in cases})
        arity = {name: len(next(c for c in cases if c['entry'] == name)['inputs'])
                 for name in entries}
        headers = out / 'headers'; headers.mkdir(exist_ok=True)
        for header in (core / 'runtime').glob('*.h'):
            shutil.copyfile(header, headers / header.name)
        objects = []
        for entry in entries:
            if entry in ('zero_success', 'zero_trap'):
                source = ROOT / 'surface/tests/programs/export_zero.vive'
            elif entry == 'sum_to':
                source = ROOT / 'surface/spec/examples/sum.vive'
            else:
                source = ROOT / 'surface/tests/programs/scalars.vive'
            generated = out / (entry + '.vive')
            run('emit-' + entry, [ROOT / 'surface/vive', 'emit-core-export',
                                  source, '--entry', entry, '--output', generated,
                                  '--map', out / (entry + '.map.json')])
            c = out / (entry + '.c')
            c.write_bytes(run('export-' + entry, [native, 'export', generated,
                                                 entry, 'vive_scalar_' + entry]))
            obj = out / (entry + '.o'); objects.append(obj)
            run('compile-' + entry, [cc, '-std=c11', '-O'+args.opt, '-I', headers, '-c', c, '-o', obj])

        references = []
        for case in cases:
            entry, values = case['entry'], case['inputs']
            # Exports with input domains import the declaring file as _source.
            refusal = input_refusal(entry, values, qualifier='_source.')
            reply = run('reference-' + case['id'], [native, 'reference',
                out / (entry + '.vive'), entry, *map(json.dumps, values)], refusal)
            if refusal:
                assert case['expected']['status'] == 'trap'
                references.append({'id': case['id'], 'input_refusal': refusal})
                continue
            raw = json.loads(reply)
            wanted = ({'status': 'err', 'result': None} if case['expected']['status'] == 'trap'
                      else {'status': 'ok', 'result': int(case['expected']['value'])})
            assert raw == wanted, (case, raw, wanted)
            references.append({'id': case['id'], 'result': raw})

        declarations, arms = [], []
        for index, entry in enumerate(entries):
            kind = 'bool' if entry in ('boolean', 'inferred_bool') else 'u64'
            params = [f'x{i}: {kind}' for i in range(arity[entry])] + ['result: *mut u64']
            declarations.append(f'    fn vive_scalar_{entry}({", ".join(params)}) -> bool;')
            inputs = [f'words[{i}]' + (' != 0' if kind == 'bool' else '') for i in range(arity[entry])] + ['&mut result']
            arms.append(f'            {index} => vive_scalar_{entry}({", ".join(inputs)}),')
        caller = '''unsafe extern "C" {
DECLARATIONS
}
fn main() {
    let path = std::env::args().nth(1).expect("case file");
    let input = std::fs::read_to_string(path).expect("read cases");
    for line in input.lines() {
        let fields: Vec<&str> = line.split('\\t').collect();
        let name = fields[0];
        let entry: usize = fields[1].parse().unwrap();
        let words: Vec<u64> = if fields[2].is_empty() { vec![] }
            else { fields[2].split(',').map(|x| x.parse().unwrap()).collect() };
        let expected_ok = fields[3] == "1";
        let expected: u64 = fields[4].parse().unwrap();
        let mut result = 0xdead_beef_f00d_fade;
        let ok = unsafe { match entry {
ARMS
            _ => unreachable!(),
        }};
        assert_eq!(ok, expected_ok, "{name}: status");
        if ok { assert_eq!(result, expected, "{name}: value"); }
        else { assert_eq!(result, 0xdead_beef_f00d_fade, "{name}: wrote on trap"); }
        println!("{{\\\"id\\\":\\\"{name}\\\",\\\"ok\\\":{ok},\\\"result\\\":{result}}}");
    }
}
'''.replace('DECLARATIONS', '\n'.join(declarations)).replace('ARMS', '\n'.join(arms))
        (out / 'caller.rs').write_text(caller)
        rows = []
        for case in cases:
            ok = case['expected']['status'] == 'ok'
            value = int(case['expected']['value']) if ok else 0
            rows.append('\t'.join([case['id'], str(entries.index(case['entry'])),
                ','.join(str(int(x)) for x in case['inputs']), str(int(ok)), str(value)]))
        (out / 'cases.tsv').write_text('\n'.join(rows) + '\n')
        (out / 'cases.json').write_text(json.dumps(cases, indent=2) + '\n')
        archive = out / 'libscalar.a'
        run('archive', [ar, 'crs', archive, *objects])
        binary = out / 'caller'
        run('rust-build', [rustc, '--edition=2021', out / 'caller.rs', '-C', 'opt-level=2',
                           '-L', 'native=' + str(out), '-l', 'static=scalar', '-o', binary])
        outputs = [json.loads(line) for line in run('rust-run', [binary, out / 'cases.tsv']).splitlines()]
        assert len(outputs) == len(cases)
        for case, result in zip(cases, outputs):
            ok = case['expected']['status'] == 'ok'
            value = int(case['expected']['value']) if ok else 0xdead_beef_f00d_fade
            assert result == {'id': case['id'], 'ok': ok, 'result': value}, (case, result)
        refused = sum('input_refusal' in row for row in references)
        report.update(status='passed', entries=entries, reference_calls=len(references) - refused,
                      input_refusals=refused,
                      rust_calls=len(outputs), references=references, rust_results=outputs)
        save()
        print(f'PASS: {len(entries)} exports, {len(references) - refused} reference, {refused} input refusals and {len(outputs)} Rust calls')
        return 0
    except Exception as error:
        report.update(status='failed', error=str(error)); save()
        print(f'FAIL: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
