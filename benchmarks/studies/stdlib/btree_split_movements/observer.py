"""Count the original packed-leaf construction events in a checked C export."""
from pathlib import Path
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'source'
FIELDS = ('leaf_shifts','directory_shifts','leaf_shift_calls','directory_shift_calls',
          'leaf_compares','directory_compares','leaf_split_moves')
PROCEDURES = ('vector_insert_reserved','move_reserved','directory_high_order','page_key_order','paged_split_off')


def instrument(unit, slots):
    def block(symbol):
        return re.search(r'^static inline bool '+symbol+r'\([^\n]+\) \{\n.*?^\}', unit, re.M|re.S)[0]

    types = {}
    for symbol in slots['vector_insert_reserved']:
        body = block(symbol)
        record = re.search(r', (vv_type_\d+) \*restrict a2\)',body)[1]
        label = 'directory' if 'typedef struct {\n  vv_buffer f0;\n} '+record+';' in unit else 'leaf'
        types[record] = label
        lines = body.splitlines()
        exchange, = (i for i,line in enumerate(lines) if '.len)) goto' in line and ' old = ' in line)
        lines[exchange] = lines[exchange].replace('; {','; if (collecting) ++'+label+'_shifts; {',1)
        marked = '\n'.join(lines).replace('return true;','if (collecting) ++'+label+'_shift_calls; return true;')
        unit = unit.replace(body,marked,1)
    if set(types.values()) != {'directory','leaf'}:
        raise ValueError(('missing directory or leaf specialization',types))
    for symbol in slots['move_reserved']:
        body = block(symbol)
        record = re.search(r'\{\n  (vv_type_\d+) s\d+;',body)[1]
        if types[record] == 'leaf':
            marked, count = re.subn(r'(\[\(\*a1\)\.len\+\+\] = s\d+;)',r'\1 if (collecting) ++leaf_split_moves;',body)
            if count != 1:
                raise ValueError((symbol,'construction split move',count))
            unit = unit.replace(body,marked,1)
    directory, = slots['directory_high_order']
    body = block(directory)
    marked = body.replace(') {\n',') {\n  inside_directory=true;\n',1)
    marked = re.sub(r'return (true|false);',r'inside_directory=false; return \1;',marked)
    unit = unit.replace(body,marked,1)
    comparison, = slots['page_key_order']
    body = block(comparison)
    marked = body.replace('return true;','if (collecting) { if (inside_directory) ++directory_compares; else ++leaf_compares; } return true;')
    unit = unit.replace(body,marked,1)
    split, = slots['paged_split_off']
    body = block(split)
    unit = unit.replace(body,body.replace(') {\n',') {\n  collecting=false;\n',1),1)
    return unit, dict(workers=slots,types=types)


def resolve(args, stage, folder, build, destination):
    # Use the real issuer's loader and enumerate every reachable specialization
    # by the source declaration location, as in the original PagedWorkers.lean.
    command = next(c for c in build['commands'] if '--run' in c)
    _, _, saved_resolver, _, entry, _ = command
    core = getattr(args,stage+'_core') or Path(build['commands'][0][0]).parents[3]
    resolver = core / 'bench/slice-match/query-only/Worker.lean'
    if not resolver.is_file():
        resolver = Path(saved_resolver)
    fixture = folder / 'input/core/bench/btree-order/keys.vive'
    prefix = resolver.read_text().split('  let some decl :=')[0]
    prefix = prefix.replace('let [path, entry, callee] := args','let path :: entry :: callees := args')
    worker = destination / 'Workers.lean'
    worker.write_text(prefix + (SOURCE / 'workers.lean.in').read_text())
    env = dict(os.environ, LEAN_PATH=str(core/'.lake/build/lib/lean'), VIVE_STDLIB=str(core/'std'))
    lines = subprocess.check_output([args.lean,'--run',worker,fixture,entry,*PROCEDURES],env=env,text=True).splitlines()
    slots = {name:[] for name in PROCEDURES}
    for line in lines:
        name, symbol = line.split()
        slots[name].append(symbol)
    return core, slots


def prepare(args, stage, folder, destination):
    receipt = destination / 'build.json'
    if receipt.is_file():
        return destination / 'observed'
    destination.mkdir(parents=True,exist_ok=True)
    build = json.loads((folder/'build.json').read_text())
    core, slots = resolve(args,stage,folder,build,destination)
    unit, symbols = instrument((folder/'pristine.c').read_text(),slots)
    (destination/'observed.c').write_text(unit)
    command = [args.cc,'-O3','-std=c11','-march=x86-64-v3','-DVIVE_OBSERVE=0',
               '-I',core/'runtime','-I',destination,SOURCE/'host.c','-o',destination/'observed']
    subprocess.run(command,check=True)
    receipt.write_text(json.dumps(dict(issuer=build['issuer'],source=build['source'],entry=build['entry'],
                                       symbols=symbols,command=list(map(str,command))),indent=2)+'\n')
    return destination / 'observed'
