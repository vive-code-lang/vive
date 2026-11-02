"""Isolate the two bounds reads in the checked borrowed-owner comparator."""
from pathlib import Path
from . import products

LEFT = 'L1: if (!(s3 < (*(*a0)).len)) goto L8;'
RIGHT = 'L2: if (!(s3 < (*(*a1)).len)) goto L8;'


def fuse(unit):
    if unit.count(LEFT) != 1 or unit.count(RIGHT) != 1:
        raise ValueError('the selected issuer did not emit the expected owner comparison')
    common = '((*(*a0)).len < (*(*a1)).len ? (*(*a0)).len : (*(*a1)).len)'
    return unit.replace(LEFT, f'L1: if (!(s3 < {common})) goto L8;').replace(RIGHT, 'L2:')


def build(args, stock, output, worker):
    output.mkdir(parents=True, exist_ok=True)
    group = stock / 'after/iter_owner'
    (output / 'unit.c').write_text(fuse((group / 'unit.c').read_text()))
    core, _ = products.compiler(args, 'after')
    checked = output / 'check'
    products.command([args.clang, *products.CFLAGS, '-I', core / 'runtime', '-I', output,
                      Path(__file__).with_name('compare.c'), '-o', checked])
    witnesses = int(products.command([checked]))
    kernel = output / 'worker.o'
    products.command([args.clang, *products.CFLAGS, '-I', core / 'runtime', '-I', output, '-DOWNER=1',
                      '-DTRAVERSE=' + worker, '-DVIVE_OBSERVE=0', '-c',
                      stock / 'current-fixture' / products.FIXTURE, '-o', kernel])
    images = {}
    driver, bridge = stock / 'driver.o', stock / 'bridge.o'
    for layout in ('clock-first', 'kernel-first'):
        objects = (driver, bridge, kernel) if layout == 'clock-first' else (kernel, bridge, driver)
        image = output / layout
        products.command([args.clang, '-Wl,-u,state_query', *objects, '-pthread', '-lm', '-ldl', '-o', image])
        images['common-length', 'iter_owner', layout] = image
    return images, witnesses
