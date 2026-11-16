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
from surface.tools.native_frontend import request


def matches(value):
    if isinstance(value, list):
        for child in value:
            yield from matches(child)
    elif isinstance(value, dict):
        if value.get('kind') == 'match':
            yield value
        for child in value.values():
            yield from matches(child)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    selection = json.loads((HERE/'sites.json').read_text())
    inputs = [HERE/'survey.py', HERE/'sites.json', HERE/'PROTOCOL.md',
              ROOT/'core/Vive/Surface/SyntaxJson.lean', ROOT/'core/Vive/Surface/Declarations.lean',
              ROOT/'core/Vive/Surface/Syntax.lean',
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
        tree = request('parse', path=site['path'], source=source)
        by_function = {decl['name']['text']: list(matches(decl['body'])) for decl in tree['declarations']
                       if decl['kind'] in ('function','implements')}
        sites = [match for items in by_function.values() for match in items]
        def direct(arm):
            return len(arm['body']) == 1 and arm['body'][0]['kind'] == 'ret'
        rows.append(dict(site, source_tokens={name:len(enc.encode(source, disallowed_special=()))
                    for name,enc in encodings.items()}, matches=len(sites),
            direct_return_arms=sum(direct(arm) for m in sites for arm in m['arms']),
            all_direct_return_matches=sum(all(direct(arm) for arm in m['arms']) for m in sites),
            matches_by_function={name:len(items) for name,items in by_function.items()}))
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
