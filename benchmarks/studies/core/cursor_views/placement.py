"""Relink the same checked objects at four offsets in the executable text."""
from copy import copy
import itertools
import json
import os
from pathlib import Path
import runpy
import statistics
import tempfile

from benchmarks.studies.core.cursor_views import products


def measure(args, root, model, cases, out):
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='placement-', dir=out) as temp:
        stage = Path(temp)
        result = observe(args, root, model, cases, stage)
        for product in stage.iterdir():
            product.replace(out / product.name)
    return result


def observe(args, root, model, cases, out):
    sampler = runpy.run_path(str(products.HERE.parents[3] / 'core/bench/btree-into/sample_clear.py'))
    out.mkdir(parents=True, exist_ok=True)
    actors = {}
    addresses = {}
    for generation, issuer in (('historical', None), ('current', 'after')):
        selected = copy(args)
        selected.state_issuer = issuer
        for form in ('stock', 'single'):
            actors[generation+'_'+form] = products.build(selected, root, form)
    expanded = []
    for pad in (0, 16, 32, 48):
        obj = out / f'padding-{pad}.o'
        assembly = f'.text\n.fill {pad},1,0x90\n.section .note.GNU-stack,"",@progbits\n'
        products.command([args.cc, '-x', 'assembler', '-c', '-', '-o', obj], input=assembly)
        expanded.extend((kind, n, mode, layout + f'-pad{pad}') for kind,n,mode,layout in cases)
        for kind, layout in dict.fromkeys((case[0], case[3]) for case in cases):
            name = layout + f'-pad{pad}'
            for arm, directory in actors.items():
                exe = out / f'{kind}-{arm}-{name}'
                driver = directory / (kind+'-driver.o')
                unit = directory / (kind+'.o')
                bodies = [driver, obj, unit] if layout == 'clock-first' else [obj, unit, driver]
                products.command([args.cc, '-Wl,-u,vive_'+kind, *bodies, '-pthread', '-lm', '-ldl', '-o', exe])
                symbols = products.command(['nm', '-S', exe]).splitlines()
                address = next(int(s.split()[0],16) for s in symbols if s.endswith(' vive_'+kind))
                addresses[exe.name] = dict(address=address, offset_mod64=address%64)
    if args.check_only:
        checks = []
        for case, arm in itertools.product(expanded, actors):
            kind, size, mode, layout = case
            text = products.command([out / f'{kind}-{arm}-{layout}', size, mode, 1])
            digest = int(text.split()[0])
            if digest != model(size, mode)[0]:
                raise ValueError((case, arm, digest))
            checks.append(dict(case=case, arm=arm, digest=digest))
        return dict(study=args.study, observer='linked text placement', addresses=addresses, checks=checks)
    cpu = args.cpu if args.cpu is not None else min(os.sched_getaffinity(0))
    arms = tuple(actors)
    sequence = sampler['balanced_orders'](arms)
    orders = [sequence[i % len(sequence)] for i in range(args.blocks or (8 if args.full else 4))]
    seed = args.seed if args.seed is not None else 349879
    sampler['measure'](out, cpu, expanded, lambda _kind,n,m:model(n,m)[0], args.target_ms or (175 if args.full else 90),
                       modes=dict.fromkeys(arms,0), seed=seed, name='placement', orders=orders,
                       pilot_ms=45 if args.full else 4, require_quiet=True, max_attempts=len(expanded)*len(orders)*4)
    samples = {r['pid']:r for r in map(json.loads,(out/'placement-samples.jsonl').read_text().splitlines())}
    groups = list(map(json.loads,(out/'placement-groups.jsonl').read_text().splitlines()))
    selected = [r for r in groups if r['accepted']]
    ratios = []
    for case,generation in itertools.product(expanded, ('historical','current')):
        paired = []
        for g in selected:
            if tuple(g['case']) != case:
                continue
            values = {samples[pid]['arm']:samples[pid]['elapsed_ns'] for pid in g['pids']}
            paired.append(values[generation+'_single']/values[generation+'_stock'])
        ratios.append(dict(case=case, generation=generation, median=statistics.median(paired), ratios=paired))
    return dict(study=args.study, observer='linked text placement', cpu=cpu, seed=seed, addresses=addresses,
                children=len(samples), attempted_groups=len(groups), selected_groups=len(selected), ratios=ratios)
