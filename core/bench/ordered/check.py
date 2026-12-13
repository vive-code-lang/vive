"""Compare map behavior and every reachable B-tree invariant on generated operation histories."""
import argparse
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
MISS = 2**32 - 1


def histories():
    for seed in range(5):
        rng = random.Random(seed)
        keys = list(range(257))
        if seed % 3 == 1:
            keys.reverse()
        elif seed % 3 == 2:
            rng.shuffle(keys)
        inserts = [(0,k,rng.randrange(256)) for k in keys]
        erases = keys.copy()
        if seed % 2: rng.shuffle(erases)
        else: erases.reverse()
        removes = [(1,k,0) for k in erases]
        reuse = [(0,k+400,42) for k in keys]
        for length in (0,9,10,43,95,129,257,258,300,410,513,514,590,771):
            yield (inserts+removes+reuse)[:length]
        mixed = [(rng.randrange(3),rng.randrange(350),rng.randrange(256)) for _ in range(1900)]
        for length in (25, 200, 555, 1024, 1900):
            yield inserts + mixed[:length]
    # The right child is full. Its promoted median is 18, which must retain
    # the original value on a duplicate. Its neighbors enter opposite halves.
    full_child = [(0, 2*k, k) for k in range(14)]
    for k in (17, 18, 19):
        yield full_child + [(0, k, 231), (2, k, 0)]
    # The retired internal node becomes a leaf whose inactive child links still
    # point into the arena. Following one would cycle on this missing key.
    insert = [(0, 2*i, i) for i in range(55)]
    remove = [(1, 2*((12*i+27) % 55), 0) for i in range(55)]
    refill = [(0, 400+2*i, i) for i in range(55)]
    yield insert + remove + refill + [(2, 491, 0)]
    # Full snapshots at every prefix cover each transition in a small tree.
    rng = random.Random(100)
    keys = list(range(45)); rng.shuffle(keys)
    edits = [(0,k,k) for k in keys]; rng.shuffle(keys)
    edits += [(1,k,k) for k in keys]
    for i in range(len(edits)+1): yield edits[:i]


def verify(exe, ops):
    raw = b''.join(bytes((op,k&255,k>>8,v)) for op,k,v in ops)
    p = subprocess.run([exe,str(len(raw))],input=raw,capture_output=True,timeout=15)
    assert p.returncode == 0, (len(ops), p.stderr.decode())
    words = [x[0] for x in struct.iter_unpack('<I',p.stdout)]
    table = {}
    for i,(op,k,v) in enumerate(ops):
        if op == 0:
            success = k not in table
            observed,resident = (MISS,MISS) if success else (v,k)
            if success: table[k] = v
        elif op == 1:
            success = k in table
            observed,resident = (table.pop(k),k) if success else (MISS,MISS)
        else:
            success = k in table
            observed,resident = table.get(k,MISS),MISS
        expected = [int(success),observed,resident,len(table)]
        assert words[4*i:4*i+4] == expected,(i,ops[i],expected,words[4*i:4*i+4])
    offset = 4*len(ops)
    root,top_node,free_node,top,free = words[offset:offset+5]
    offset += 5
    nodes = words[offset:offset+top_node]; offset += top_node
    links = words[offset:offset+top]; offset += top
    entries = [words[i:i+3] for i in range(offset,len(words),3)]
    assert len(entries) == top
    used_nodes, used_entries, depths = set(), set(), set()
    ordered = []
    def walk(node, lo, hi, depth):
        assert node%20 == 0 and 20 <= node < top_node and node not in used_nodes, (node,top_node)
        used_nodes.add(node)
        count = nodes[node]
        child = nodes[node+10]
        assert (int(bool(child)) if node == root else 4) <= count <= 9, (node, count, depth)
        if not child: depths.add(depth)
        last = lo
        for pos in range(count):
            entry = nodes[node+1+pos]
            live,key,value = entries[entry]
            assert live and entry not in used_entries and last < key < hi and table[key]==value
            used_entries.add(entry)
            if child: walk(nodes[node+10+pos],last,key,depth+1)
            ordered.append(key); last=key
        if child: walk(nodes[node+10+count],last,hi,depth+1)
    walk(root,-1,65536,0)
    assert ordered==sorted(table) and len(depths)==1
    vacant_nodes = set()
    while free_node:
        assert free_node not in vacant_nodes and free_node not in used_nodes
        vacant_nodes.add(free_node); free_node=nodes[free_node]
    assert used_nodes|vacant_nodes == set(range(20,top_node,20))
    vacant_entries = set()
    while free:
        index=free-1
        assert index not in vacant_entries and not entries[index][0]
        vacant_entries.add(index); free=links[index]
    assert used_entries|vacant_entries == set(range(top))
    return next(iter(depths))


def main(sanitize, entry):
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)
        for name in ('map_projections.vive', 'iter_steps.vive', 'key_value.vive', 'word_ranges.vive'):
            shutil.copy(CORE/'std'/name,tmp/name)
        source=tmp/'shape.vive'
        source.write_text((CORE/'std/btree.vive').read_text()+'\n'+(HERE/'shape.inc').read_text())
        native=CORE/'.lake/build/bin/nativeC'
        c=tmp/'shape.c';c.write_bytes(subprocess.check_output([native,'export',source,'shape_trace','vive_shape']))
        cc=os.environ.get('CC','gcc')
        flags=['-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else []
        exe=tmp/'shape'
        subprocess.run([cc,'-std=c11','-O2',*flags,'-I',CORE/'runtime',f'-DSHAPE_ENTRY={int(entry)}',HERE/'shape_driver.c',HERE.parent/'byte_trace_driver.c',c,'-o',exe],check=True)
        cases=operations=max_depth=0
        for ops in histories():
            max_depth=max(max_depth,verify(exe,ops));cases+=1;operations+=len(ops)
        print(f'{cases} B-tree snapshots, {operations} operation results, height through {max_depth+1} levels; all occupancies, key ranges, leaf depths and free lists agree')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitize',action='store_true')
    parser.add_argument('--entry',action='store_true',help='use occupied/vacant tickets for insertion')
    args=parser.parse_args()
    main(args.sanitize,args.entry)
