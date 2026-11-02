"""Find checked export calls in the two measured DefraDB async workers."""
import re
import subprocess

from products import ARMS

EXPORTS = {'vive_limit_action','vive_backward_next'}
WORKERS = {'limit':'LimitNode','cursor':'CursorNode'}


def command(*argv):
    return subprocess.check_output(argv,text=True)


def text_section(path):
    row = next(line for line in command('readelf','-WS',path).splitlines() if ' .text ' in line)
    fields = row.split(' .text ',1)[1].split()
    address, offset, size = (int(value,16) for value in fields[1:4])
    with path.open('rb') as file:
        file.seek(offset)
        return address,file.read(size)


def inspect(base, directory):
    directory.mkdir(exist_ok=True)
    result = {}
    for arm in ARMS:
        measured, named = base/arm/'node',base/arm/'symbols'
        address, body = text_section(measured)
        if (address,body) != text_section(named):
            raise ValueError(f'{arm}: named and measured .text differ')
        names, exports, relatives = {},{},{}
        for line in command('nm','-SC',named).splitlines():
            fields = line.split(maxsplit=3)
            if len(fields)!=4:
                continue
            start, size, _, name = fields
            if name in EXPORTS:
                exports[int(start,16)] = name
            for worker, node in WORKERS.items():
                if name.endswith('PlanNode>::next::{closure#0}') and '::'+node+' as ' in name:
                    names[worker] = (int(start,16),int(size,16),name)
        for row in command('readelf','-rW',measured).splitlines():
            match = re.match(r'^\s*([\da-f]+)\s+\S+\s+R_X86_64_RELATIVE\s+([\da-f]+)\s*$',row)
            if match and int(match[2],16) in exports:
                relatives[int(match[1],16)] = exports[int(match[2],16)]
        workers = {}
        for worker in WORKERS:
            start, size, name = names[worker]
            assembly = command('objdump','-d',f'--start-address={start}',f'--stop-address={start+size}',measured)
            (directory/(arm+'-'+worker+'.asm')).write_text(assembly)
            transfers = []
            for line in assembly.splitlines():
                branch = re.search(r'\b(?:callq?|jmpq?)\s+',line)
                if not branch:
                    continue
                direct = re.match(r'([\da-f]+)\b',line[branch.end():])
                indirect = re.search(r'\(%rip\).*?#\s*([\da-f]+)\b',line)
                target = exports.get(int(direct[1],16)) if direct else None
                if indirect:
                    target = relatives.get(int(indirect[1],16))
                if target:
                    transfers.append(dict(target=target,instruction=line.strip()))
            workers[worker] = dict(start=hex(start),bytes=size,symbol=name,export_transfer_sites=transfers)
        result[arm] = dict(text_address=hex(address),text_bytes=len(body),text_identical=True,
                           standalone_exports={hex(a):n for a,n in exports.items()},workers=workers)
    return result
