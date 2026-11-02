"""Read the original whole, outlined call and three-part Callgrind windows."""
from functools import cache
from pathlib import Path
import re
import subprocess

MASK = (1 << 64) - 1


@cache
def digest(kind, n, pivot, reverse):
    h = 7
    owner = kind == "map-owner"
    if owner:
        h = ((h * 33 + pivot) * 33 + pivot + 3_000_000) & MASK
    count = min(n, pivot // 2)
    groups = (range(count), range(count, n))
    for part, group in enumerate(reversed(groups) if reverse else groups):
        if part:
            h = (h * 33 + 0xfeed) & MASK
        for i in group:
            rank = 2*i + 1
            fields = (rank, rank+1_000_000, rank, rank+2_000_000) if owner else (rank, rank+2_000_000)
            for value in fields:
                h = (h * 33 + value) & MASK
    return h


def profile(path, edge=False, part=None, trigger=None):
    lines = path.read_text().splitlines()
    def field(name):
        return next(line[len(name) + 2:] for line in lines if line.startswith(name + ': '))
    total = int(field('totals'))
    if field('events') != 'Ir' or total <= 0:
        raise ValueError((path, 'guest instructions', total))
    if part and (int(field('part')) != part or field('desc: Trigger') != trigger or int(field('summary')) != total):
        raise ValueError((path, 'phase boundary', part, trigger))
    cost = None
    if edge:
        labels = {}
        for line in lines:
            match = re.match(r'^c?fn=\((\d+)\) (.+)', line)
            if match:
                labels[match[1]] = match[2]
        hits = []
        for i,line in enumerate(lines[:-2]):
            if line.startswith('cfn='):
                name = line[4:]
                match = re.fullmatch(r'\((\d+)\)(?: (.+))?', name)
                if match:
                    name = labels[match[1]]
                if name == 'xatu_split_region' and lines[i+1].startswith('calls='):
                    hits.append((int(lines[i+1].split()[0][6:]), int(lines[i+2].split()[-1])))
        if sum(x[0] for x in hits) != 1:
            raise ValueError((path, 'one split call', hits))
        cost = sum(x[1] for x in hits)
    return int(field('pid')), total, cost


def capture(exe, row, root, ordinal):
    kind, frame, scope, role = row['kind'], row['frame'], row['scope'], row['role']
    public = {'rust':'rust_btree_work', 'cpp':'cpp_btree_work'}.get(role, 'vive_btree_work')
    symbol = 'xatu_split_region' if scope == 'outlined-split' else public
    dest = root / f'{ordinal:04d}-{row["stage"]}-{role}.cg'
    options = ['--dump-before=xatu_split_region','--dump-after=xatu_split_region'] if scope == 'phases' else []
    cmd = ['valgrind','--quiet','--tool=callgrind','--collect-atstart=no','--toggle-collect='+symbol,
           *options, '--callgrind-out-file='+str(dest), str(exe), *map(str, frame)]
    child = subprocess.run(cmd, text=True, capture_output=True, check=True)
    expected = digest(kind, frame[0], frame[1], frame[3])
    if child.stderr or int(child.stdout) != expected or row['digest'] != expected:
        raise ValueError((exe, frame, child.stdout, child.stderr, expected))
    result = dict(stage=row['stage'], role=role, kind=kind, frame=frame, scope=scope, digest=expected,
                  original_pid=row.get('pid'), argv=list(map(str,cmd)))
    if scope == 'phases':
        parts = [profile(Path(str(dest) + suffix), part=i, trigger=trigger)
                 for suffix,i,trigger in (('.1',1,options[0]),('.2',2,options[1]),('',3,'Program termination'))]
        pid, = {r[0] for r in parts}
        values = [r[1] for r in parts]
        result.update(pid=pid, phases=values, ir=sum(values), edge=values[1])
    else:
        pid,ir,edge = profile(dest, scope == 'outlined-whole')
        result.update(pid=pid,ir=ir,edge=edge)
    return result
