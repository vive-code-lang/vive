"""Run the original resident-query, reference, and query-only allocator witnesses."""
import itertools
import json
import subprocess

from benchmarks.studies.stdlib.slice_traversal_clocks import operators
from benchmarks.studies.core.owner_iterator_branches import products
from benchmarks.toolchain_sources import archive


def run(args, panel, cases, roles, images, expected, directory, out):
    kinds = tuple(dict.fromkeys(c[0] for c in cases))
    modes = tuple(dict.fromkeys(c[2] for c in cases))
    repeats = (3,) if panel is operators.OWNER_ORDER else (1, 3)
    linked = references = 0
    for kind, size, mode in itertools.product(kinds, (0, 1, 4, 17, 4096, 65536), modes):
        digest = expected(size, mode)
        for role, layout, count in itertools.product(roles.values(), ('clock-first', 'kernel-first'), repeats):
            value = int(products.command([images[role, kind, layout], size, mode, count]).split()[0])
            if value != digest * count % (1 << 64):
                raise ValueError((kind, size, mode, role, value, digest))
            linked += 1
        if size <= 17 and panel is not operators.OWNER_ORDER:
            for role in set(roles.values()) - {'rust', 'cpp'}:
                core, _ = products.compiler(args, role, panel.source)
                source = directory / role / panel.source.directory / 'workload.vive'
                result = json.loads(products.command([core / '.lake/build/bin/nativeC', 'reference', source,
                                                      kind, size, mode, '--fuel', '5000000'], cwd=core))
                if result != dict(status='ok', result=digest):
                    raise ValueError((role, kind, size, mode, result))
                references += 1

    audit = out / 'allocation'
    audit.mkdir(parents=True, exist_ok=True)
    audit_source = 'core/bench/owned-vector/alloc_audit.c'
    archive(args.repo, panel.source.revision, [audit_source], audit)
    driver, meter = audit / 'driver.o', audit / 'audit.o'
    products.command([args.clang, *products.CFLAGS, '-DPREPARE=prepare_query', '-DKERNEL=run_query',
                      '-DOWNED_ALLOC_AUDIT=1', '-c', directory / 'inputs' / products.DRIVER, '-o', driver])
    products.command([args.clang, *products.CFLAGS, '-c', audit / audit_source, '-o', meter])
    counted = {}
    audited_roles = {'cpp': 'cpp'} if panel is operators.OWNER_ORDER and not args.shipping else roles
    for label, role in audited_roles.items():
        rows = []
        for kind in kinds:
            worker = directory / role / kind / ('stock.a' if role == 'rust' else 'worker.o')
            image = audit / (role + '-' + kind)
            linker = args.clangxx if role == 'cpp' else args.clang
            products.command([linker, driver, directory / 'bridge.o', meter, worker, '-pthread', '-lm', '-ldl', '-o', image])
            for size, mode in itertools.product((4096, 65536), modes):
                result = subprocess.run([image, str(size), str(mode), '3'], text=True, capture_output=True, check=True)
                counts = list(map(int, result.stderr.split()))
                if counts != [0] * 6 or int(result.stdout.split()[0]) != expected(size, mode) * 3 % (1 << 64):
                    raise ValueError((label, kind, size, mode, counts))
                rows.append(dict(kind=kind, size=size, mode=mode, counts=counts))
        counted[label] = rows
    return dict(linked_queries=linked, reference_queries=references, zero_allocation_queries=counted)
