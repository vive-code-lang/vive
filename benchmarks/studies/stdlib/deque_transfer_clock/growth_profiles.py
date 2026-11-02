"""Count allocations and attributed guest instructions for one complete original client call."""
import json
import os
from pathlib import Path
import re
import subprocess


def guest_counts(program, kind, arm, n, mode, symbol, output, digest):
    profile = output / f'{kind}-{arm}-{program.name.rsplit("-", 2)[-2]}.callgrind'
    run = subprocess.run(['valgrind', '--quiet', '--tool=callgrind', '--collect-atstart=no',
                          '--toggle-collect=' + symbol, '--callgrind-out-file=' + str(profile),
                          program, str(n), str(mode), '1'], text=True, capture_output=True, check=True,
                         env=os.environ | {'LD_BIND_NOW': '1'})
    if int(run.stdout.split()[0]) != digest(kind, n, mode):
        raise ValueError(f'{program} returned an unexpected result under Callgrind')
    annotated = subprocess.check_output(['callgrind_annotate', '--inclusive=no', '--auto=no',
                                        '--show-percs=no', '--threshold=100', profile], text=True)
    profile.with_suffix('.txt').write_text(annotated)
    total, = [int(line.split(':')[1]) for line in profile.read_text().splitlines() if line.startswith('summary:')]
    functions = []
    for line in annotated.splitlines():
        match = re.match(r'^\s*([\d,]+)\s+(.+:.+)$', line)
        if match:
            functions.append({'Ir': int(match[1].replace(',', '')), 'function': match[2]})
    if total <= 0 or not functions:
        raise ValueError(f'{symbol} collected no attributed instructions')
    return {'Ir': total, 'exclusive_functions': functions, 'stdout': run.stdout.strip()}


def observe(args, sources, original, frozen, geometries, digest, output):
    base = sources / 'preserve/core/bench/owned-vector'
    cflags = ['-O3', '-std=c11', '-march=x86-64-v3']
    audit = output / 'alloc_audit.o'
    subprocess.run([args.cc, *cflags, '-c', base / 'alloc_audit.c', '-o', audit], check=True)
    rows = []
    for kind, n, mode in geometries:
        for arm in ('preserve', 'full', 'spare', 'before', 'after', 'cpp', 'rust'):
            control = arm in ('cpp', 'rust')
            lang = arm if control else 'vive'
            symbol = ('run_' if control else 'vive_') + kind
            root = frozen if arm in ('before', 'after', 'cpp') else original
            provider = root / ('preserve' if arm == 'rust' else arm)
            if arm == 'cpp':
                obj = provider / 'controls.o'
            elif arm == 'rust':
                obj = (original if args.family == 'existing' else provider) / 'rust.a'
            else:
                obj = provider / (kind + '.o')
            stem = f'{kind}-{arm}'
            driver, exe = output / (stem + '-audit.o'), output / (stem + '-audit')
            subprocess.run([args.cc, *cflags, '-DKERNEL=' + symbol, '-DOWNED_ALLOC_AUDIT=1', '-c',
                            base / 'driver.c', '-o', driver], check=True)
            subprocess.run([args.cxx if arm == 'cpp' else args.cc, driver, audit, obj,
                            '-pthread', '-lm', '-ldl', '-o', exe], check=True)
            result = subprocess.run([exe, str(n), str(mode), '1'], text=True, capture_output=True, check=True)
            counts = dict(zip(('malloc', 'calloc', 'initial_realloc', 'free', 'resize', 'size16'),
                              map(int, result.stderr.split()), strict=True))
            if (int(result.stdout.split()[0]) != digest(kind, n, mode)
                    or counts['malloc'] + counts['calloc'] + counts['initial_realloc'] != counts['free']):
                raise ValueError(f'{stem} allocation audit differs from its checked lifecycle')
            profiles = {}
            for layout in ('clock-first', 'kernel-first'):
                program = provider / f'{kind}-{lang}-{layout}'
                profiles[layout] = guest_counts(program, kind, arm, n, mode, symbol, output, digest)
            rows.append({'kind': kind, 'n': n, 'mode': mode, 'arm': arm, 'allocations': counts,
                         'object_bytes': obj.stat().st_size, 'guest': profiles})
    (output / 'report.json').write_text(json.dumps({'family': args.family, 'diagnostic': 'one complete call',
                                                    'rows': rows}, indent=2) + '\n')


def placement(args, tree, frozen, revision, lifecycle, digest, output):
    """Change only Clang's inlining of the frozen fill_word and deque push helpers."""
    from benchmarks.toolchain_sources import prepare_core
    from clock import grade
    from wrap_products import LAYOUTS, link_driver

    kind, symbol = 'ring_word', 'vive_ring_word'
    text = (frozen / 'after/ring_word.c').read_text()
    core = args.after_core or prepare_core(args.repo, args.issuers or args.cache, revision)
    driver = tree / 'core/bench/owned-vector/driver.c'
    flags = ['-O3', '-std=c11', '-march=x86-64-v3']
    variants = {'baseline': (), 'fill': (3,), 'push': (5,), 'both': (3, 5)}
    counted, checks = {}, 0
    for arm, workers in variants.items():
        directory = output / arm
        directory.mkdir()
        unit, obj = directory / 'ring_word.c', directory / 'ring_word.o'
        code = text
        for worker in workers:
            declaration = f'static inline bool vv_p_{worker}('
            if code.count(declaration) != 2:
                raise ValueError(f'frozen C has no matching declaration and body for vv_p_{worker}')
            code = code.replace(declaration, '__attribute__((always_inline)) ' + declaration)
        unit.write_text(code)
        subprocess.run([args.cc, *flags, '-I', core / 'runtime', '-DVIVE_OBSERVE=0',
                        '-c', unit, '-o', obj], check=True)
        link_driver(args.cc, flags, driver, directory, kind, arm, symbol, obj)
        counted[arm] = {}
        for layout in LAYOUTS:
            exe = output / f'{kind}-{arm}-{layout}'
            exe.symlink_to(directory / exe.name)
            for n in (0, 1, 4, 17, 4096, 65536):
                for mode in range(10):
                    value = int(subprocess.check_output([exe, str(n), str(mode), '1']).split()[0])
                    if value != digest(kind, n, mode):
                        raise ValueError(f'{arm} {layout} {n} {mode} has a different public result')
                    checks += 1
            counted[arm][layout] = guest_counts(exe, kind, arm, 4096, 8, symbol, output, digest)
    cells = [(kind, 4096, 8, layout) for layout in LAYOUTS]
    lifecycle.measure(output, args.cpu, cells, digest, args.target_ms or 20,
                      modes=dict.fromkeys(variants, 0), seed=args.seed or 614951, name='placement')
    result = grade(output, 'placement', digest)
    result.update(complete_results=checks, variants=variants, guest=counted)
    (output / 'report.json').write_text(json.dumps(result, indent=2) + '\n')
