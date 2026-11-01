#!/usr/bin/env python3
"""Reproduce an exploratory AST census; not a semantic or token-efficiency test."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from surface.compiler.model import Node
from surface.compiler.parser import Parser


def walk(value):
    if isinstance(value, list):
        for child in value:
            yield from walk(child)
    elif isinstance(value, Node):
        yield value
        yield from walk(value.children)
        if value.kind == 'match':
            yield from walk(value.value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    selection = json.loads((HERE/'sites.json').read_text())
    inputs = [HERE/'survey.py', HERE/'sites.json', HERE/'PROTOCOL.md',
              ROOT/'surface/compiler/model.py', ROOT/'surface/compiler/parser.py',
              *(ROOT/site['path'] for site in selection['sites'])]
    relative = sorted(path.relative_to(ROOT).as_posix() for path in inputs)
    subprocess.check_output(['git', 'ls-files', '--error-unmatch', '--', *relative], cwd=ROOT)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *relative], cwd=ROOT).returncode == 0
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    encodings = {name:tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')}
    rows = []
    for site in selection['sites']:
        path = ROOT/site['path']; source = path.read_text()
        assert path.read_bytes() == subprocess.check_output(
            ['git', 'show', selection['source']+':'+site['path']], cwd=ROOT)
        parsed = Parser(source, allow_imports=True)
        _, _, functions = parsed.parse()
        matches = [node for fn in functions.values() for node in walk(fn.body) if node.kind == 'match']
        direct = lambda arm: len(arm.children) == 1 and arm.children[0].kind == 'return'
        rows.append(dict(site, source_tokens={name:len(enc.encode(source, disallowed_special=()))
                    for name,enc in encodings.items()}, matches=len(matches),
            direct_return_arms=sum(direct(arm) for node in matches for arm in node.value),
            all_direct_return_matches=sum(all(direct(arm) for arm in node.value) for node in matches),
            matches_by_function={name:sum(node.kind=='match' for node in walk(fn.body))
                                 for name,fn in functions.items()}))
    assert commit == subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative], cwd=ROOT).returncode == 0
    report = dict(status='exploratory-structure-only', counting_source=commit,
        tracked_inputs_clean=True, inputs=relative, selection=selection,
        tokenizer='tiktoken '+tiktoken.__version__, rows=rows,
        totals={field:sum(row[field] for row in rows) for field in
                ('matches','direct_return_arms','all_direct_return_matches')},
        limits=['Visible, nonrandom development fixtures; no application-frequency inference.',
            'Parser structure only; no fresh type/Core/native checking.',
            'Per-file source excludes dependencies/providers; no efficiency ratio.',
            'No proposed grammar, behavior, compile-time, whole-agent or binary-size result.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['totals']))


if __name__ == '__main__':
    main()
