#!/usr/bin/env python3
"""Inventory complete authored stored-choice controls at their execution pins."""
import argparse
import json
from pathlib import Path
import subprocess

import tiktoken

ROOT = Path(__file__).resolve().parents[3]
SURFACE = 'surface/tests/resources/stored-choice/surface/'
PEER = 'core/bench/resource/escaping-choice/'


def read(path):
    return json.loads((ROOT / path).read_text())


def pinned(revision, path):
    return subprocess.check_output(['git', 'show', revision + ':' + path], cwd=ROOT, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    surface = read('docs/research/results/stored-choice-surface.json')
    control = read('docs/research/results/stored-choice-reconciled.json')
    assert surface['status'] == control['status'] == 'passed'
    sp, cp = surface['source_revision'], control['source_and_tools']
    authored = {'surface': [SURFACE + p for p in ('client.vive', 'provider.vive', 'entry.vive.inc')],
                'core': [PEER + 'client.vive']}
    shared = [PEER + p for p in ('choice.vive', 'handles.vive', 'host.c', 'provider.c', 'allocations.h')]
    for path in shared + authored['core']:
        assert pinned(sp, path) == pinned(cp, path), 'changed shared source requires a new comparison'
    report = dict(status='counted', surface_source_and_tools=sp, core_source_and_tools=cp,
        tokenizer_version=tiktoken.__version__, authored_paths=authored, shared_paths=shared,
        observations='Six selected physical inputs agree; Surface domain/trap behavior is additional and not fully matched by the Core control',
        gate_status='ineligible: full semantic and whole-agent gates remain open', tokenizers={},
        limits='Offline source inventory only. Include the Core facade and scalar ABI adapter. Imports are literal authored paths; comments are retained. Shared sources include the same libraries and physical observer/provider. No retrieval, repair, agent usage, generated C, runtime/toolchain footprint or timing is measured. Ratios are not an efficiency acceptance result.')
    for name in ('cl100k_base', 'o200k_base'):
        encoder = tiktoken.get_encoding(name)
        rows = {}
        for side, paths in authored.items():
            revision = sp if side == 'surface' else cp
            pieces = {path: len(encoder.encode(pinned(revision, path))) for path in paths}
            rows[side] = dict(files=pieces, total=sum(pieces.values()))
        common = {path: len(encoder.encode(pinned(sp, path))) for path in shared}
        rows['shared'] = dict(files=common, total=sum(common.values()))
        rows['surface_over_core_authored'] = rows['surface']['total'] / rows['core']['total']
        rows['surface_over_core_with_shared'] = (rows['surface']['total'] + rows['shared']['total']) / (rows['core']['total'] + rows['shared']['total'])
        report['tokenizers'][name] = rows
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({name: {side: row[side]['total'] for side in ('surface', 'core', 'shared')}
                      for name, row in report['tokenizers'].items()}))


if __name__ == '__main__':
    main()
