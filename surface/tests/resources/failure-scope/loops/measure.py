#!/usr/bin/env python3
"""Inventory qualified scope and explicit Surface artifacts; never a timing test."""
import argparse
import importlib
import importlib.metadata
import json
from pathlib import Path
import re
import subprocess
import sys

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
evidence = importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--explicit-artifacts', type=Path, required=True)
    p.add_argument('--scope-artifacts', type=Path, required=True)
    p.add_argument('--report', type=Path, required=True)
    args = p.parse_args()
    args.report.parent.mkdir(parents=True, exist_ok=True)
    assert not args.report.exists(), 'use a fresh report path'
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).strip()
    roots = dict(explicit=args.explicit_artifacts.resolve(), scope=args.scope_artifacts.resolve())
    records = {name: json.loads((root / 'report.json').read_text()) for name, root in roots.items()}
    for record in records.values():
        evidence.validate(record)
        assert record.get('source_suite', 'baseline') == 'baseline'
    assert records['explicit']['route'] == 'ordinary-explicit-reader-policy-controls-v1'
    assert records['scope']['route'] == 'internal-retained-reader-loop-scope-v1'
    data = dict(status='running', source_revision=pin, comparator='Explicit Surface cleanup; not a handwritten Core control',
        commands=[], artifact_sources={name: dict(source=r['source_revision'], core_tools=r['core_tools_built_from'])
            for name, r in records.items()}, tokenizer=dict(package='tiktoken', version=importlib.metadata.version('tiktoken')),
        source_tokens=[], native=[],
        scope='Historical qualified O2 artifacts under the same recorded compiler/flags. Source inventory includes whole clients and a separately charged common fixture. No new execution, timing, complete deployment or whole-agent/Core token claim.')
    def norm(value):
        value = str(value)
        for name, root in roots.items():
            value = value.replace(str(root), '$' + name.upper() + '_RUNS')
        return value.replace(str(ROOT), '$VIVE_ROOT')
    def run(label, argv):
        result = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, timeout=30)
        data['commands'].append(dict(label=label, argv=[norm(x) for x in argv],
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        assert result.returncode == 0 and not result.stderr, (label, result.stdout, result.stderr)
        return result.stdout
    def source(revision, path):
        return subprocess.check_output(['git', 'show', revision + ':' + str(path.relative_to(ROOT))],
                                       cwd=ROOT, text=True)
    common_paths = [HERE.parents[1] / 'loops/provider.vive', HERE / 'observer.c']
    common = []
    for path in common_paths:
        text = source(records['explicit']['source_revision'], path)
        assert text == source(records['scope']['source_revision'], path)
        common.append(text)
    data['common_fixture_paths'] = [str(p.relative_to(ROOT)) for p in common_paths]
    for policy in ('keep', 'replace'):
        explicit = source(records['explicit']['source_revision'], HERE / ('manual-' + policy + '.vive'))
        scope = source(records['scope']['source_revision'], HERE / 'reader.vive.in').replace('@POLICY@', policy)
        assert scope == next(row['source'] for row in records['scope']['surface'] if row['label'].startswith(policy + '-'))
        for encoding in ('o200k_base', 'cl100k_base'):
            tokenizer = tiktoken.get_encoding(encoding)
            count = lambda text: len(tokenizer.encode(text))
            shared = sum(map(count, common))
            data['source_tokens'].append(dict(policy=policy, encoding=encoding,
                scope=count(scope), explicit=count(explicit), common_fixture=shared,
                scope_with_fixture=count(scope)+shared, explicit_with_fixture=count(explicit)+shared))
        for strategy in ('inline', 'shared'):
            for entry in ('run', 'early'):
                label = policy + '-' + strategy + '-' + entry
                row = dict(policy=policy, strategy=strategy, entry=entry)
                compilers, flags = [], []
                for name, root in roots.items():
                    commands = {c['label']: c for c in records[name]['commands']}
                    compilers.append(commands['compiler-version']['stdout'])
                    build = commands[label + '-O2-build']['argv']
                    flags.append(build[:3])
                    assert build[:3] == ['clang-18', '-std=c11', '-O2']
                    directory = root / 'native' / label
                    binary = directory / 'O2'
                    sections = run(name + '-' + label + '-sections', ['size', '-A', '-d', str(binary)])
                    sizes = {fields[0]: int(fields[1]) for line in sections.splitlines()
                             if len(fields := line.split()) == 3 and fields[0].startswith('.') and fields[1].isdigit()}
                    symbols = run(name + '-' + label + '-symbols', ['nm', '-S', '--size-sort', str(binary)])
                    export = next(int(line.split()[1], 16) for line in symbols.splitlines()
                                  if len(line.split()) == 4 and line.split()[3] == 'vive_loop')
                    dependencies = run(name + '-' + label + '-dependencies', ['readelf', '-d', str(binary)])
                    needed = re.findall(r'\(NEEDED\).*?\[([^]]+)\]', dependencies)
                    row[name] = dict(elf_bytes=binary.stat().st_size, c_bytes=(directory/'generated.c').stat().st_size,
                                     text_bytes=sizes['.text'], export_bytes=export, needed=needed)
                assert compilers[0] == compilers[1] and flags[0] == flags[1]
                assert row['scope']['needed'] == row['explicit']['needed']
                data['native'].append(row)
    data['status'] = 'passed'
    args.report.write_text(json.dumps(data, indent=2) + '\n')
    print('PASS: eight matched native rows and four complete Surface source token rows; all losses retained')


if __name__ == '__main__':
    main()
