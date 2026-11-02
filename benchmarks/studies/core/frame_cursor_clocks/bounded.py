"""Run the first recorded block of the two full DefraDB frames."""
import csv
import json
import os
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

FRAMES = {'limit': 5, 'cursor': 4}
PADDING = 64


def tsv(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter='\t'))


def write_rows(path, rows):
    with path.open('w') as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def frame(row):
    return FRAMES.get(row['task']) == int(row['n'])


def programs(cache, phase, recipe, build):
    base = cache / 'programs' / recipe['source_revision'] / phase
    base.mkdir(parents=True, exist_ok=True)
    for receipt in base.glob('*/recipe.json'):
        if json.loads(receipt.read_text()) == recipe:
            return receipt.parent, True
    dest = Path(tempfile.mkdtemp(prefix='native-', dir=base))
    build(dest)
    pending = dest / 'recipe.tmp'
    pending.write_text(json.dumps(recipe, indent=2)+'\n')
    pending.replace(dest / 'recipe.json')
    return dest, False


def replay(args, spec, cores, driver, ports, original, out, cpu):
    sys.path.insert(0, str(driver / 'core/bench/optimizer/fixed-loads'))
    import measure_fixed as placement
    import measure as controls

    os.sched_setaffinity(0, {cpu})
    tools = {'CC': args.cc, 'CXX': args.cxx, 'RUSTC': args.rustc}
    os.environ.update(tools)
    recipe = {'source_revision': spec['source_revision'], 'port_revision': spec['port'],
              'issuers': {}, 'tools': {}, 'frames': FRAMES, 'padding': PADDING}
    for role, core in cores.items():
        binary = core / '.lake/build/bin/nativeC'
        recipe['issuers'][role] = [spec[role], str(binary), binary.stat().st_mtime_ns]
    for name, command in tools.items():
        recipe['tools'][name] = [command, controls.run(command, '--version').stdout.splitlines()[0]]
    params = SimpleNamespace(cpu=cpu, ports=ports, port_revision=spec['port'],
                             parent=cores['parent']/'.lake/build/bin/nativeC', parent_revision=spec['parent'],
                             candidate=cores['candidate']/'.lake/build/bin/nativeC', candidate_revision=spec['candidate'])
    placement.PADS = (PADDING,)
    controls.TASKS = tuple(FRAMES)

    def build_placement(dest):
        for role, core in cores.items():
            placement.build(core, ports, dest/role, args.cc)

    def call(program, row, count):
        task, n = row['task'], int(row['n'])
        result = controls.run(program, str(controls.TASKS.index(task)), str(n), str(count))
        elapsed, digest = map(int, result.stdout.split())
        if digest != controls.expected(task, n, count):
            raise ValueError(f'{program.name} produced {digest} for {task}, {n} words, {count} calls')
        return elapsed, digest, result.stderr

    phases = {}
    for phase in args.phase or ('placement', 'controls'):
        paired = phase == 'placement'
        build = build_placement if paired else lambda dest: controls.build(params, dest)
        native, reused = programs(args.cache, phase, recipe, build)
        dest = out/phase
        dest.mkdir(parents=True, exist_ok=True)
        selected = [row for row in tsv(original/('native.tsv' if paired else 'controls.tsv'))
                    if frame(row) and row['trial'] == '0' and row.get('address_mod_64', '0') == '0']
        summary = {'timings': len(selected), 'work_order_digest_match': True,
                   'warmup_witnesses': len(selected), 'prepared_products_reused': reused}
        warmups = []

        def warmup(program, row):
            _, digest, _ = call(program, row, 8192)
            warmups.append({'task': row['task'], 'n': row['n'], 'arm': row['arm'],
                            'calls': 8192, 'digest': digest})

        if paired:
            layouts = []
            differences = []
            for row in tsv(original/'layout.tsv'):
                if row['case'] not in FRAMES or int(row['padding']) != PADDING:
                    continue
                arm, task = row['arm'], row['case']
                residue, extent = placement.address(native/arm/f'{task}-{PADDING}', 'vive_entry')
                if residue != int(row['address_mod_64']):
                    raise ValueError(f'{arm} {task} entered at residue {residue}')
                if extent != int(row['public_text_bytes']):
                    differences.append([arm, task, PADDING, int(row['public_text_bytes']), extent])
                layouts.append(row | {'address_mod_64': residue, 'public_text_bytes': extent})
            write_rows(dest/'layout.tsv', layouts)
            summary.update(placements=len(layouts), different_symbol_extents=differences)
            for task, n in FRAMES.items():
                for arm in placement.ARMS:
                    warmup(native/arm/f'{task}-{PADDING}', {'task': task, 'n': n, 'arm': arm})
        else:
            allocations = []
            for row in tsv(original/'allocations.tsv'):
                if not frame(row):
                    continue
                _, digest, raw = call(native/f"{row['task']}-{row['arm']}-audit", row, int(row['calls']))
                malloc, calloc, aligned, freed, resized, _ = map(int, raw.split())
                events = malloc + calloc + aligned
                if (events, freed, resized, digest) != (int(row['allocations']), int(row['frees']), 0, int(row['digest'])):
                    raise ValueError(f"{row['task']} {row['arm']} changed allocation or output")
                allocations.append(row | {'allocations': events, 'frees': freed, 'digest': digest})
                warmup(native/f"{row['task']}-{row['arm']}", row)
            write_rows(dest/'allocations.tsv', allocations)
            summary['allocation_receipts'] = len(allocations)
        write_rows(dest/'warmups.tsv', warmups)
        rows = []
        for row in selected:
            task, arm = row['task'], row['arm']
            program = native/arm/f'{task}-{PADDING}' if paired else native/f'{task}-{arm}'
            elapsed, digest, _ = call(program, row, int(row['calls']))
            if elapsed <= 0 or digest != int(row['digest']):
                raise ValueError(f'{task} {arm} changed the original timed output')
            rows.append(row | {'cpu': cpu, 'elapsed_ns': elapsed, 'digest': digest})
        write_rows(dest/'timings.tsv', rows)
        phases[phase] = summary
    return phases
