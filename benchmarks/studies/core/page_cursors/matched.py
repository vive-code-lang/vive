#!/usr/bin/env python3
"""Compare checked loop bodies behind one current wrapper at four code placements."""
import argparse
import itertools
import json
from pathlib import Path
import random
import statistics
import subprocess

from history import HERE
from pages import TAPES
from replay import orders, page_observation


def split(unit, symbol):
    body, public = unit.split('\nbool ' + symbol + '(', 1)
    hidden = '__attribute__((visibility("hidden"))) bool page_worker'
    worker = body.replace('static inline bool vv_p_0', hidden).replace('"values.h"', '"vive_core.h"')
    declaration = next(line for line in worker.splitlines() if line.startswith(hidden) and line.endswith(';'))
    wrapper = '#include "vive_core.h"\n' + declaration + '\nbool vive_copy_page(' + public.replace('vv_p_0(', 'page_worker(')
    return worker, wrapper


def compile_c(cc, runtime, out, name, body):
    src, obj = out / (name + '.c'), out / (name + '.o'); src.write_text(body)
    subprocess.run([cc, '-std=c11', '-O3', '-march=native', '-fPIC', '-I', runtime, '-c', src, '-o', obj], check=True)
    return obj


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--build', type=Path, required=True, help='Stock native bench build')
    cli.add_argument('--inputs', type=Path, required=True, help='Stock portable inputs')
    cli.add_argument('--pages', type=Path, required=True, help='core-page-cursor-products artifacts')
    cli.add_argument('--mechanisms', type=Path, required=True, help='core-page-cursor-c-mechanisms artifacts')
    cli.add_argument('--runtime', type=Path, required=True, help='Post-unification Core runtime header directory')
    cli.add_argument('--cc', default='clang'); cli.add_argument('--cxx', default='clang++')
    cli.add_argument('--out', type=Path, required=True); cli.add_argument('--seed', type=int, default=4107)
    cli.add_argument('--blocks', type=int, default=2); cli.add_argument('--cell', choices=TAPES, action='append')
    cli.add_argument('--offset', type=int, choices=(0, 16, 32, 48), action='append')
    args = cli.parse_args(); out=args.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    current, wrapper = split((args.inputs / 'kernels/mixed_endian_page/after.c').read_text(), 'vive_bench_mixed_endian_page')
    parent, _ = split((args.pages / 'parent.c').read_text(), 'vive_copy_page')
    selected, _ = split((args.pages / 'selected.c').read_text(), 'vive_copy_page')
    fast_gate = next(line for line in parent.splitlines() if line.startswith('#if ') and '__clang__' in line and '__x86_64__' in line)
    slow = parent.replace(fast_gate, '#if 0')
    count_only = (args.mechanisms / 'count.c').read_text().replace('"values.h"', '"vive_core.h"')
    common = compile_c(args.cc, args.runtime, out, 'wrapper', wrapper)
    objects = {name: compile_c(args.cc, args.runtime, out, name, body) for name, body in
               [('current', current), ('old-slow', slow), ('bounded', parent), ('count-only', count_only), ('carried', selected)]}
    stocks = args.build.resolve() / 'native/mixed_endian_page'
    objects['cpp'], objects['rust'] = stocks / 'cpp.o', stocks / 'rust.o'
    objects['tuned'] = out / 'tuned.o'
    subprocess.run([args.cxx, '-O3', '-march=native', '-std=c++17', '-fPIC', '-c', HERE / 'tuned.cpp', '-o', objects['tuned']], check=True)
    driver = out / 'driver'; subprocess.run([args.cc, '-O2', HERE / 'page_driver.c', '-ldl', '-o', driver], check=True)
    notes, images = {}, {}
    offsets = args.offset or (0, 16, 32, 48); cells = args.cell or ('wide-page',)
    for offset in offsets:
        pad, obj = out / f'pad-{offset}.S', out / f'pad-{offset}.o'
        pad.write_text('.text\n.p2align 4\n' + (f'.fill {offset},1,0x90\n' if offset else '') + '.section .note.GNU-stack,"",@progbits\n')
        subprocess.run([args.cc, '-c', pad, '-o', obj], check=True)
        for role, worker in objects.items():
            image = out / f'{role}-{offset}.so'
            subprocess.run([args.cc, '-nostartfiles', '-shared', '-Wl,--build-id=none', obj, worker, common, '-o', image], check=True)
            images[role,offset] = image
            symbols = subprocess.check_output(['nm','-S',image],text=True).splitlines()
            entry, size, *_ = next(line.split() for line in symbols if line.endswith(' page_worker'))
            notes[f'{role}/{offset}'] = dict(worker_address=int(entry,16), worker_text_bytes=int(size,16))
            for cell in TAPES:
                page_observation(driver, cell, image, 1)
    schedule=json.loads((HERE/'original-schedule.json').read_text())['pages']
    tasks=[(cell, offset, block, order) for cell, offset in itertools.product(cells,offsets)
           for block,order in enumerate(orders(tuple(objects),args.blocks))];random.Random(args.seed).shuffle(tasks)
    observations=[]
    for cell,offset,block,order in tasks:
        rows={role:page_observation(driver,cell,images[role,offset],schedule[cell]) for role in order}
        observations.append(dict(cell=cell,offset=offset,block=block,order=order,results=rows))
    summary={}
    for cell,offset in itertools.product(cells,offsets):
        rows=[b['results'] for b in observations if b['cell']==cell and b['offset']==offset]
        medians={r:statistics.median(b[r]['cpu']/b[r]['reps'] for b in rows) for r in objects}
        ratios={r:statistics.median(b['current']['cpu']/b[r]['cpu'] for b in rows) for r in objects}
        summary[f'{cell}/{offset}']=dict(cpu_ns_per_conversion=medians,current_over=ratios)
    for name in ('current','old-slow'):
        subprocess.run(['objcopy','--only-section=.text','-O','binary',objects[name],out/(name+'.text')],check=True)
    (out/'report.json').write_text(json.dumps(dict(seed=args.seed,blocks=args.blocks,placement=notes,
        disabled_prefix_gates=parent.count(fast_gate),current_and_old_slow_text_equal=(out/'current.text').read_bytes()==(out/'old-slow.text').read_bytes(),
        checks_per_image=len(TAPES),summary=summary,observations=observations),indent=2)+'\n')

if __name__=='__main__':
    main()
