"""Build the historical wrapped deque clients in both original object orders."""
import subprocess

LAYOUTS = ('clock-first', 'kernel-first')


def link_driver(cc, flags, driver_source, products, kind, arm, symbol, obj, linker=None):
    driver = products / f'{kind}-{arm}-driver.o'
    subprocess.run([cc, *flags, '-DKERNEL=' + symbol, '-c', driver_source, '-o', driver], check=True)
    for layout, objects in zip(LAYOUTS, ((driver, obj), (obj, driver)), strict=True):
        subprocess.run([linker or cc, '-Wl,-u,' + symbol, *objects, '-pthread', '-lm', '-ldl',
                        '-o', products / f'{kind}-{arm}-{layout}'], check=True)


def existing_products(out, tree, compiler, cc, rustc, rust):
    core = tree / 'core'
    here = core / 'bench/deque-gap'
    flags = ['-O3', '-std=c11', '-march=x86-64-v3']
    driver = core / 'bench/owned-vector/driver.c'
    if not rust.is_file():
        subprocess.run([rustc, '--edition=2021', '--crate-type=staticlib', '-Copt-level=3',
                        '-Ctarget-cpu=x86-64-v3', '-Cpanic=abort', here / 'controls.rs', '-o', rust], check=True)
    for kind in ('wrap_words', 'wrap_owners'):
        unit, obj = out / (kind + '.c'), out / (kind + '.o')
        symbol = 'vive_' + kind
        unit.write_bytes(subprocess.check_output([compiler / '.lake/build/bin/nativeC', 'export',
                                                 here / (kind + '.vive'), kind + '_run', symbol]))
        subprocess.run([cc, *flags, '-I', compiler / 'runtime', '-DVIVE_OBSERVE=0',
                        '-c', unit, '-o', obj], check=True)
        link_driver(cc, flags, driver, out, kind, 'vive', symbol, obj)
        link_driver(cc, flags, driver, out, kind, 'rust', 'run_' + kind, rust)
