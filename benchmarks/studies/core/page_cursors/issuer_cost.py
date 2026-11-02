#!/usr/bin/env python3
"""Count guest instructions for the seven complete nativeC exports in the page-cursor selection."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile

import history

SOURCES = {'mp3_reorder': 'ports/ffmpeg/mpaudio/spectral.vive', 'vcr1_row': 'ports/ffmpeg/vcr1/vcr1.vive',
           'pam_decode': 'ports/ffmpeg/pam/pam.vive', 'sha1_update': 'ports/defradb/sha1/sha1.vive',
           'docid_v5': 'ports/defradb/docid_v5/uuid.vive', 'rest_mutation_reply': 'ports/defradb/natural_rest/reply.vive',
           'block_sha256': 'ports/defradb/block_sha256/digest.vive'}


def read_ir(path):
    with path.open() as f:
        for line in f:
            if line.startswith('summary:'):
                return int(line.split()[1])
    raise ValueError(f'Callgrind did not report Ir in {path}')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--repo', type=Path, default=history.REPO)
    cli.add_argument('--cache', type=Path, default=history.REPO / '.research-cache/benchmarks/page-cursors')
    cli.add_argument('--lake', default='lake'); cli.add_argument('--valgrind', default='valgrind')
    cli.add_argument('--packet', type=Path); cli.add_argument('--before-core', type=Path); cli.add_argument('--core', type=Path)
    cli.add_argument('--root', choices=SOURCES, action='append'); cli.add_argument('--full', action='store_true')
    cli.add_argument('--pair', choices=('broad', 'final', 'pre-post'), action='append')
    cli.add_argument('--check-only', action='store_true'); cli.add_argument('--artifacts', type=Path); cli.add_argument('--report', type=Path)
    args = cli.parse_args(); roots = args.root or (SOURCES if args.full else ('mp3_reorder',))
    choices = {'broad': ('parent', 'broad'), 'final': ('parent', 'selected'), 'pre-post': ('before', 'after')}
    selected = args.pair or (['broad', 'final'] + (['pre-post'] if args.before_core and args.core else []) if args.full else
                            ['pre-post'] if args.before_core and args.core else ['final'])
    if 'pre-post' in selected and not (args.before_core and args.core):
        cli.error('--pair pre-post needs --before-core and --core')
    pairs = [choices[p] for p in selected]; roles = {r for pair in pairs for r in pair}
    old_roles = [r for r in history.ROLES if r in roles]
    tools = (history.products(args.repo, args.cache.resolve(), args.packet.resolve() if args.packet else None, args.lake, old_roles)
             if old_roles else {})
    for role, core in (('before', args.before_core), ('after', args.core)):
        if role in roles:
            core = core.resolve(); tools[role] = core / '.lake/build/bin/nativeC', core / 'runtime'
    with tempfile.TemporaryDirectory(prefix='vive-page-issuers-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve(); out.mkdir(parents=True, exist_ok=True)
        legacy = out / 'source-storage'; unified = out / 'source-core'
        paths = history.port_sources(args.repo)
        history.archive(args.repo, history.PUBLIC, paths, legacy)
        vcr_legacy = out / 'vcr1-storage'; vcr_unified = out / 'vcr1-core'
        if 'vcr1_row' in roots:
            history.archive(args.repo, '407e65755f812c964b73077f99f056c2c89525a9', ['ports/ffmpeg/avutil/decoder_planes.vive',
                'core/std/strided_range.vive', 'core/std/strided_disjoint.vive'], vcr_legacy)
            root_input = vcr_legacy / SOURCES['vcr1_row']; root_input.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(history.HERE / 'inputs/vcr1-e72.vive', root_input)
            shutil.copytree(vcr_legacy, vcr_unified, dirs_exist_ok=True)
        shutil.copytree(legacy, unified, dirs_exist_ok=True)
        for src in (*unified.rglob('*.vive'), *vcr_unified.rglob('*.vive')):
            src.write_text(''.join(line for line in src.read_text().splitlines(keepends=True) if line.strip() != 'import storage'))
        products, observations, pairs_summary = {}, [], {}
        for root in roots:
            products[root] = {}
            for role, (native, runtime) in tools.items():
                old = 'import storage' in (runtime.parent / 'std/bit_reader_le.vive').read_text().splitlines()
                src = (vcr_legacy if old else vcr_unified) if root == 'vcr1_row' else (legacy if old else unified)
                target = out / root / role; target.mkdir(parents=True, exist_ok=True)
                command = [str(native), 'export', str(src / SOURCES[root]), root, 'vive_' + root]
                env = os.environ | {'LEAN_NUM_THREADS': '1', 'VIVE_STDLIB': str(src / 'core/std')}
                unit = target / 'unit.c'
                with unit.open('wb') as f: subprocess.run(command, env=env, stdout=f, check=True)
                products[root][role] = command, env, unit
            for left, right in pairs:
                x, y = products[root][left][2], products[root][right][2]
                entry = dict(emitted_C_bytes={left: x.stat().st_size, right: y.stat().st_size},
                             equal_C=filecmp.cmp(x, y, shallow=False))
                pairs_summary.setdefault(root, {})[left + '/' + right] = entry
                if args.check_only: continue
                counts = {left: [], right: []}
                sequence = ((left, right), (right, left)) if args.full else ((left, right),)
                for rep, order in enumerate(sequence):
                    for role in order:
                        command, env, unit = products[root][role]; prefix = f'{left}-{right}-{rep}'
                        profile = unit.parent / (prefix + '.cg'); log = unit.parent / (prefix + '.log')
                        with unit.open('wb') as f:
                            subprocess.run([args.valgrind, '--tool=callgrind', '--cache-sim=no', '--branch-sim=no',
                                '--callgrind-out-file=' + str(profile), '--log-file=' + str(log), *command], env=env, stdout=f, check=True)
                        ir = read_ir(profile); counts[role].append(ir)
                        observations.append(dict(root=root, pair=[left, right], role=role, rep=rep, guest_instructions=ir))
                entry['guest_instructions'] = counts
                entry['right_over_left'] = statistics.median(a / b for a, b in zip(counts[right], counts[left]))
        result = dict(study='core-page-cursor-issuer-cost', original_parent=history.PARENT, original_selected=history.SELECTED,
                      public_ports=history.PUBLIC, vcr1_source='registered R39 E72 shipped input', pairs=pairs_summary,
                      observations=observations, whole_compiler_processes=len(observations))
        text = json.dumps(result, indent=2) + '\n'
        if args.report: args.report.write_text(text)
        else: print(text, end='')

if __name__ == '__main__':
    main()
