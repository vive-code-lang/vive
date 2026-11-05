#!/usr/bin/env python3
"""Check the immediate read-payload guards in two qualified R1 products.

This deliberately recognizes one reviewed emitted shape, not arbitrary Core.
Admission, custody and native cleanup remain separate obligations.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import sys


ANCHOR = '    v := read_reader(h)?;'
LOCATION = (25, 10)


def require(value, message):
    if not value:
        raise ValueError(message)


def check(text, mapping, source):
    source_lines = source.splitlines()
    require(len(source_lines) >= 25 and source_lines[24] == ANCHOR,
            'changed independent Source call anchor')
    marks = {}
    for row in mapping['mappings']:
        line = row['core_line']
        require(type(line) is int and 1 <= line <= len(text.splitlines()),
                'source-map line outside the product')
        require(line not in marks, 'duplicate product source-map line')
        marks[line] = (row['line'], row['column'])
    found, current, procedure = [], [], None
    for number, line in enumerate(text.splitlines(), 1):
        instruction = line.strip()
        if re.match(r'^(?:private\s+)?proc\s+', line):
            require(procedure is None, 'nested Core procedure')
            procedure, current = instruction, []
        elif instruction == 'end' and procedure is not None:
            label_rows = [(s[:-1], i) for i, s in current
                          if re.fullmatch(r'[A-Za-z_]\w*:', s)]
            labels = dict(label_rows)
            require(len(labels) == len(label_rows), 'duplicate procedure label')
            for call_line, call in current:
                if not call.startswith('call read_reader '):
                    continue
                match = re.fullmatch(r'call read_reader ([A-Za-z_]\w*) ([A-Za-z_]\w*)'
                                     r' -> ([A-Za-z_]\w*) ([A-Za-z_]\w*)', call)
                require(match is not None, 'unreviewed read-call shape')
                _, payload, good, bad = match.groups()
                require(good != bad, 'merged selected read exits')
                require(marks.get(call_line) == LOCATION, 'read-call Source mapping changed')
                guards = []
                for label in (good, bad):
                    require(label in labels, 'missing same-procedure return label')
                    following = [(i, s) for i, s in current
                                 if i > labels[label] and s and not s.startswith('#')]
                    require(following, 'empty read-return path')
                    guard_line, guard = following[0]
                    require(re.fullmatch(r'le ' + re.escape(payload) + r' 63 else [A-Za-z_]\w*', guard)
                            is not None, 'first payload instruction is not its domain guard')
                    require(marks.get(guard_line) == LOCATION, 'payload-guard Source mapping changed')
                    guards.append(dict(label=label, line=guard_line, instruction=guard))
                found.append(dict(procedure=procedure, line=call_line,
                                  payload=payload, guards=guards))
            procedure = None
        elif procedure is not None:
            current.append((number, instruction))
    require(procedure is None and len(found) == 1, 'changed selected read-call count')
    return found


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args(argv)
    path = Path(__file__).with_name('audit.py')
    spec = importlib.util.spec_from_file_location('_vive_guard_primary_audit', path)
    audit = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = audit
    spec.loader.exec_module(audit)
    checker_revision = audit.git('rev-parse', 'HEAD').strip()
    own_path = Path(__file__).resolve().relative_to(audit.ROOT).as_posix()
    audit.same(Path(__file__).read_text(), audit.git('show', checker_revision + ':' + own_path),
               'product checker must match its committed revision')
    data = audit.decode(args.report.read_text())
    audit.same((data['source_revision'], data['core_tools_built_from'], data['status']),
               (audit.SOURCE, audit.CORE, 'passed-count-resource-R1-75-and-explicit-while'),
               'first-guard check requires the selected sealed primary')
    runtime, helpers, _ = audit.pinned_runtime()
    contracts = runtime.contracts(audit.SOURCE, audit.CORE, data['artifacts_relative'],
                                  git=audit.git, h=helpers)
    require(runtime.validate_report(data, contracts, helpers) is True, 'primary validation failed')
    audit.physical_files(data, args.report.absolute())
    files = {row['path']: row['text'] for row in data['files']}
    source = files['$RUN_ROOT/sources/legacy-candidate/source.vive']
    results = []
    for style in ('inline', 'shared'):
        base = '$RUN_ROOT/native/legacy-candidate-run-' + style + '/'
        text, mapping = files[base + 'generated.vive'], audit.decode(files[base + 'source-map.json'])
        facts = check(text, mapping, source)
        rejected = []
        for index, guard in enumerate(facts[0]['guards']):
            lines = text.splitlines()
            lines[guard['line'] - 1] = lines[guard['line'] - 1].replace(' 63 else ', ' 18446744073709551615 else ')
            try:
                check('\n'.join(lines), mapping, source)
            except ValueError:
                rejected.append(index)
            else:
                raise ValueError('widened immediate guard escaped product check')
        results.append(dict(style=style, product=facts, widened_guards_rejected=rejected))
    print(json.dumps(dict(status='passed-immediate-read-payload-product-check',
        source_revision=audit.SOURCE, actual_Core_build=audit.CORE,
        checker_revision=checker_revision, products=results,
        limits='Two retained qualified products and four in-memory structural corruptions. '
               'No new target execution or admitted counterfeit; no general CFG, cleanup or native proof.')))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
