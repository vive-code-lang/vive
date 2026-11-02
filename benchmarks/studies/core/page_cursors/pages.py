"""Build original checked page callers, source forms and native controls."""
import os
from pathlib import Path
import subprocess

from history import HERE, REPO
from mechanisms import intervention, page_worker

CASE = REPO / 'benchmarks/cases/core/optimizer/mixed_endian_page'
TAPES = ('one', 'four', 'full-page', 'wide-page', 'helper-fails', 'partial-src', 'partial-dst', 'partial-tags')
FORMS = {'two': 'val start:word output:word marks:word',
         'output': 'val start:word output:word val marks:word',
         'marker': 'val start:word val output:word marks:word',
         'locals': 'val start:word val output:word val marks:word',
         'source': 'start:word val output:word val marks:word'}
SOURCE_TAPES = ('one', 'full-page', 'wide-page', 'helper-fails')
MECHANISM_TAPES = ('one', 'four', 'full-page', 'wide-page', 'helper-fails', 'partial-tags')


def emit(native, source, name, unit, std):
    with unit.open('wb') as output:
        subprocess.run([native, 'export', source, name, 'vive_' + name], stdout=output, check=True,
                       env=os.environ | {'VIVE_STDLIB': str(std), 'LEAN_NUM_THREADS': '1'})


def shared(cc, runtime, unit, image):
    subprocess.run([cc, '-O3', '-std=c11', '-fPIC', '-shared', '-I', runtime, unit, '-o', image], check=True)


def source_form(out, name):
    source = out / 'page.vive'
    source.write_text('import storage\n' + (CASE / 'page.vive').read_text().replace(FORMS['two'], FORMS[name]))
    return source


def checked(out, name, tools, cc):
    out.mkdir(parents=True, exist_ok=True)
    src = source_form(out, name)
    images, units = {}, {}
    for role, (native, runtime) in tools.items():
        unit, image = out / (role + '.c'), out / (role + '.so')
        emit(native, src, 'copy_page', unit, runtime.parent / 'std')
        shared(cc, runtime, unit, image)
        images[role], units[role] = image, unit.read_text()
    return images, units


def controls(out, runtime, args, roles):
    wrapper = out / 'wrapper.c'
    wrapper.write_text((HERE / 'wrapper.c').read_text().replace('"vive_core.h"', '"values.h"'))
    obj = out / 'wrapper.o'
    subprocess.run([args.cc, '-O3', '-std=c11', '-fPIC', '-I', runtime, '-c', wrapper, '-o', obj], check=True)
    images = {}
    source_files = {'cpp': CASE / 'baseline.cpp', 'tuned': HERE / 'tuned.cpp', 'rust': CASE / 'baseline.rs'}
    for role in roles:
        source = source_files[role]
        compiled = out / (role + ('.a' if role == 'rust' else '.o'))
        command = ([args.rustc, '--crate-type=staticlib', '--edition=2021', '-C', 'opt-level=3', '-C', 'panic=abort',
                    '-C', 'relocation-model=pic', source, '-o', compiled] if role == 'rust' else
                   [args.cxx, '-std=c++17', '-O3', '-fPIC', '-c', source, '-o', compiled])
        subprocess.run(command, check=True)
        image = out / (role + '.so')
        subprocess.run([args.cc, '-shared', obj, compiled, '-ldl', '-lpthread', '-lm', '-o', image], check=True)
        images[role] = image
    return obj, images


def with_wrapper(out, role, source, wrapper, runtime, cc):
    unit, obj, image = (out / (role + suffix) for suffix in ('.c', '.o', '.so'))
    unit.write_text(source)
    subprocess.run([cc, '-O3', '-std=c11', '-fPIC', '-I', runtime, '-c', unit, '-o', obj], check=True)
    subprocess.run([cc, '-shared', wrapper, obj, '-o', image], check=True)
    return image


def build(study, out, tools, args, selected_cells):
    driver = out / 'page-driver'
    subprocess.run([args.cc, '-std=c11', '-O2', HERE / 'page_driver.c', '-ldl', '-o', driver], check=True)
    products, notes = {}, {}
    if study == 'source':
        for name in dict.fromkeys(cell.split('/')[0] for cell in selected_cells):
            images, units = checked(out / name, name, tools, args.cc)
            notes[name] = {role: {'local_cursors': text.count('uint64_t *const vv_outer_'), 'C_bytes': len(text)}
                           for role, text in units.items()}
            notes[name]['broad_matches_selected'] = units['broad'] == units['selected']
            for tape in TAPES:
                for image in images.values():
                    subprocess.run([driver, HERE / 'tapes' / (tape + '.bin'), '1', image], check=True, stdout=subprocess.DEVNULL)
            for cell in selected_cells:
                if cell.startswith(name + '/'):
                    products[cell] = {'parent': images['parent'], 'broad': images['broad'], 'null': images['broad']}
        return driver, products, notes
    images, units = checked(out, 'two', tools, args.cc)
    runtime = tools['parent'][1]
    wrapper, native = controls(out, runtime, args, ('cpp', 'rust', 'tuned') if study == 'pages' else ('tuned',))
    if study == 'pages':
        notes['broad_matches_selected'] = units['broad'] == units['selected']
        for cell in TAPES:
            subprocess.run([driver, HERE / 'tapes' / (cell + '.bin'), '1', images['selected']], check=True, stdout=subprocess.DEVNULL)
        workers = {role: with_wrapper(out, role + '-common', page_worker(units[role]), wrapper, runtime, args.cc)
                   for role in ('parent', 'broad')}
        roles = {'parent': images['parent'], 'broad': images['broad'], 'broad-common': workers['broad'],
                 'parent-common': workers['parent'], 'rust': native['rust'], 'cpp': native['cpp'],
                 'tuned': native['tuned'], 'null': workers['broad']}
    else:
        original = page_worker(units['parent'])
        roles = {role: with_wrapper(out, role, intervention(original, role), wrapper, runtime, args.cc)
                 for role in ('base', 'count', 'promoted', 'both', 'fast', 'fastcount')}
        roles.update(tuned=native['tuned'], null=roles['base'])
    return driver, dict.fromkeys(selected_cells, roles), notes
