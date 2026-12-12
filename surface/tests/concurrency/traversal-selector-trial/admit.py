# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Requires the saved selector's actual Surface CLI, not a text recognizer."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SITE = 'traverse data with mark;'
WINDOW = 'data[1..len - 1]'


def change(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'expected one {old!r}')
    return text.replace(old, new)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--candidate', type=Path, required=True)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--current-port', action='store_true', help='exercise the explicitly gated current-source candidate')
    args = ap.parse_args()
    out = args.output.resolve()
    out.mkdir()
    cli = args.candidate.resolve(strict=True)
    rows = []

    def invoke(case, *argv, expected=0, enable=True):
        flags = ['--experimental-one-join'] if args.current_port and enable else []
        p = subprocess.run([cli, *argv, *flags], capture_output=True, text=True, timeout=60)
        if p.returncode != expected:
            raise ValueError(f'{case}: expected exit {expected}, got {p.returncode}: {p.stderr or p.stdout}')
        row = dict(case=case, exit=p.returncode)
        rows.append(row)
        if expected:
            row['diagnostic'] = json.loads(p.stderr)['diagnostic']
        return p.stdout

    path = HERE / 'window.vive'
    text = path.read_text()
    if args.current_port:
        invoke('selector disabled by default', 'check', path, expected=2, enable=False)
        refused = rows[-1]['diagnostic']
        if refused['code'] != 'S_TRAVERSAL' or 'explicit one-join opt-in' not in refused['message']:
            raise ValueError(('default admission', refused))
        identifier = out / 'identifier.vive'
        identifier.write_text('module old; domain W=0..10; pub run(x:W)->W { traverse := x; return traverse; }\n')
        for enabled in (False, True):
            result = json.loads(invoke(f'ordinary identifier opt-in={enabled}', 'run', identifier,
                                       '--entry', 'run', '--inputs', '7', enable=enabled))
            if result != {'status': 'ok', 'value': 7}:
                raise ValueError(('ordinary identifier', result))
    record = json.loads(invoke('window', 'check', path))
    if record['core_admission'] != 'not-run':
        raise ValueError('unexpected Surface check contract')
    generated, mapping = out / 'shared.vive', out / 'map.json'
    invoke('public shared-call export', 'emit-core-export', path, '--entry', 'run', '--calls', 'shared',
           '--export-name', 'traverse', '--output', generated, '--map', mapping)
    if not args.current_port and generated.read_bytes() != (HERE / 'emitted.vive').read_bytes():
        raise ValueError('public export differs from retained Core')
    site_line = next(i for i, s in enumerate(text.splitlines(), 1) if SITE in s)
    physical = generated.read_text().splitlines()
    mapped = [physical[r['core_line']-1] for r in json.loads(mapping.read_text())['mappings'] if r['line'] == site_line]
    if not any('parallel walk_traverse_walk_1' in line for line in mapped) or sum('lane[offset,1] logical ignored' in line for line in mapped) != 1:
        raise ValueError('public selector is not mapped to both the split and the singleton visit')

    indexed = change(text, 'cell[0]=173;', 'cell[0]=(Index(cell[0]) ^ logical ^ (logical >> 8)) & 255;')
    fallible = text.replace('logical:Index)->Index', 'logical:Index)->Result[Index,Index]')
    fallible = change(fallible, 'return logical;', 'return Err(logical);')
    # Show the compared bodies are legal as ordinary functions without the selector.
    for label, body in [('prior-index', indexed), ('after-write', fallible)]:
        ordinary = out / f'{label}-ordinary.vive'
        ordinary.write_text(change(body, SITE, ''))
        invoke(label + ' ordinary export', 'emit-core-export', ordinary, '--entry', 'single')

    def reject(label, body, code, line_with, token, reason):
        src = out / (label + '.vive')
        src.write_text(body)
        invoke(label, 'check', src, expected=2)
        diag = rows[-1]['diagnostic']
        matches = [(i, line) for i, line in enumerate(body.splitlines(), 1) if line_with in line]
        (line, spelling), = matches
        column = spelling.index(token) + 1
        if (diag['code'], diag['line'], diag['column']) != (code, line, column) or reason not in diag['message']:
            raise ValueError(f'{label}: expected {code} at {line}:{column} ({reason}), got {diag}')

    for name, body in [('prior-index', indexed), ('after-write', fallible)]:
        reject(name, body, 'S_TRAVERSAL', SITE, 'mark', 'storing one literal byte at zero')
    overlap = change(change(text, 'data:Bytes,bias', 'data:Bytes,edit other:Bytes,bias'), WINDOW+',0', WINDOW+','+WINDOW+',0')
    reject('overlapping-actuals', overlap, 'S_VIEW', 'visited := walk', 'walk', 'distinct incoming roots')
    saved = change(text, 'visited := walk(256,'+WINDOW, 'saved := '+WINDOW+';\n    visited := walk(256,saved')
    reject('escaping-window', saved, 'S_VIEW', 'saved :=', '[', 'call-local')
    reject('readonly', change(text, 'walk(empty:Index,edit data', 'walk(empty:Index,view data'), 'S_VIEW', SITE, 'data', 'original incoming edit Bytes')
    reject('missing-spawn', change(text, ' !{spawn}', ''), 'S_EFFECT', 'pub run(', 'run', 'requires explicit spawn authority')
    if args.current_port:
        (out / 'sibling.vive').write_text('module sibling; pub domain W=0..10;\n')
        reject('imports', change(text, 'module traversal_window;', 'module traversal_window;\nimport sibling as sib;'),
               'S_TRAVERSAL', SITE, 'traverse', 'without imports or providers')
        reject('nested', change(text, SITE, 'if true { '+SITE+' }'),
               'S_TRAVERSAL', SITE, 'traverse', 'function scope')
        invoke('public inline export', 'emit-core-export', path, '--entry', 'run', '--calls', 'inline',
               '--export-name', 'traverse', '--output', out / 'inline.vive')
    (out / 'admission.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(f'{len(rows)} matched Surface commands; {sum(bool(r["exit"]) for r in rows)} located refusals')


if __name__ == '__main__':
    main()
