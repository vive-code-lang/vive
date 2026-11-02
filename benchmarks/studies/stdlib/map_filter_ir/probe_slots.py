"""Attribute the extra sparse keep instructions to their actual linked addresses."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from current_keep import REVISIONS
from prepare import MARKER, ROOT, prepare
from run import expected


def instructions(file):
    counts = Counter()
    inside, edge = False, False
    for line in file.read_text().splitlines():
        if line.startswith('fn='):
            inside, edge = line == 'fn=' + MARKER, False
        elif inside and line.startswith('calls='):
            edge = True
        elif inside and re.fullmatch(r'0x[\da-f]+ \d+', line):
            address, count = line.split()
            if not edge:
                counts[int(address, 16)] += int(count)
            edge = False
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--current', action='store_true')
    args = parser.parse_args()
    rev = REVISIONS['after']
    if args.current:
        _, _, products = prepare(args.cache.resolve()/'after', args.repo, args.lake, rev, rev)
    else:
        _, _, products = prepare(args.cache.resolve(), args.repo, args.lake)
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    summary = []
    for kind in ('word', 'owner'):
        exe = products/kind/'vive'
        disasm = subprocess.check_output(['objdump','-d','-w','--disassemble='+MARKER,exe], text=True)
        (out/(kind+'.objdump')).write_text(disasm)
        assembly = {int(f[0].strip()[:-1],16):f[2].strip() for line in disasm.splitlines()
                    if len(f:=line.split('\t')) >= 3}
        profiles = []
        for sparse in (0,1):
            file = out/f'{kind}-{sparse}.cg'
            argv = ['valgrind','--tool=callgrind','--quiet','--collect-atstart=no','--toggle-collect='+MARKER,
                    '--dump-instr=yes','--dump-line=no','--collect-jumps=yes','--compress-pos=no',
                    '--compress-strings=no','--callgrind-out-file='+str(file),exe,'65536','0',str(sparse)]
            answer = int(subprocess.check_output(argv,env=os.environ|{'LD_BIND_NOW':'1'},text=True))
            if answer != expected(65536,0): raise ValueError((kind,sparse,answer))
            profiles.append(instructions(file))
        dense,sparse = profiles
        changes = [dict(pc=hex(pc),assembly=assembly[pc],dense=dense[pc],sparse=sparse[pc],delta=sparse[pc]-dense[pc])
                   for pc in dense.keys()|sparse.keys() if sparse[pc]!=dense[pc]]
        summary.append(dict(kind=kind,dense_Ir=sum(dense.values()),sparse_Ir=sum(sparse.values()),
                            changes=sorted(changes,key=lambda x:(-abs(x['delta']),x['pc']))))
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print([(r['kind'],r['sparse_Ir']-r['dense_Ir']) for r in summary])


if __name__=='__main__':
    main()
