#!/usr/bin/env python3
"""Conservative generic-function family inventory from identical shipping code."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]


def erase_explicit_type_arguments(name):
    """Erase only balanced ::<...> arguments, retaining receiver/trait identities."""
    out=[];at=0
    while True:
        begin=name.find('::<',at)
        if begin<0:return ''.join(out)+name[at:]
        out.append(name[at:begin]+'::<...>')
        cursor=begin+3;depth=1
        while cursor<len(name) and depth:
            if name[cursor]=='<':depth+=1
            elif name[cursor]=='>' and name[cursor-1]!='-':depth-=1
            cursor+=1
        if depth:return name  # Unknown syntax is kept distinct.
        at=cursor


def main():
    baseline=json.loads((ROOT/'docs/vive/results/defra-baseline-rust.json').read_text())
    assert baseline['diagnostic_code_identity']
    raw=ROOT/'experiments/out/defra-baseline/logs/rust-cli-symbols.nm'
    digest=hashlib.sha256(raw.read_bytes()).hexdigest()
    assert digest==baseline['artifacts'][0]['symbol_attribution']['raw_sha256']
    symbols=[]
    for line in raw.read_text().splitlines():
        m=re.match(r'^([0-9a-f]+)\s+([0-9a-f]+)\s+([tTwW])\s+(.+)$',line)
        if m and int(m[2],16):symbols.append((int(m[1],16),int(m[2],16),m[4]))
    groups={};covered_end=0;total=0
    for start,size,name in sorted(symbols,key=lambda row:(row[0],-row[1],row[2])):
        unique=max(0,start+size-max(start,covered_end));covered_end=max(covered_end,start+size)
        total+=unique
        if not unique:continue
        family=erase_explicit_type_arguments(name)
        if family==name:continue
        row=groups.setdefault(family,dict(family=family,unique_executable_bytes=0,physical_bodies=0,smallest_body_bytes=unique,largest_body_bytes=0,examples=[]))
        row['unique_executable_bytes']+=unique;row['physical_bodies']+=1
        row['smallest_body_bytes']=min(row['smallest_body_bytes'],unique)
        row['largest_body_bytes']=max(row['largest_body_bytes'],unique)
        if len(row['examples'])<2:row['examples'].append(dict(symbol=name,unique_bytes=unique))
    repeated=sorted((row for row in groups.values() if row['physical_bodies']>1),key=lambda row:-row['unique_executable_bytes'])
    family_sum=sum(row['unique_executable_bytes'] for row in repeated)
    assert total==baseline['artifacts'][0]['symbol_attribution']['unique_symbol_bytes']
    report=dict(scope='Generic family inventory from actual retained code, not an estimate of removable bytes',
                commit=baseline['commit'],recorded_at=datetime.now(timezone.utc).isoformat(),nm_sha256=digest,
                code_identity_verified=True,total_unique_symbol_bytes=total,repeated_families=len(repeated),
                repeated_family_code_bytes=family_sum,largest_families=repeated[:50],
                runtime_family_bytes=sum(g['unique_text_bytes'] for g in baseline['artifacts'][0]['symbol_attribution']['groups']
                                         if g['owner'].startswith(('wasmtime','cranelift','pulley')) or g['owner']=='regalloc2'),
                limitations=['Only explicit turbofish type arguments are normalized; receiver/trait identities remain distinct',
                             'Aliases and overlaps contribute bytes only once; variants are distinct physical bodies',
                             'Different layouts, comparators, effects and captured environments can require different bodies',
                             'Dictionary code/data, indirection and lost inlining must be measured before choosing sharing',
                             'Family totals are not savings predictions; no generic source rewrite or application optimization is implied'])
    destination=ROOT/'docs/vive/results/defra-retained-families.json'
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['repeated_families','repeated_family_code_bytes','runtime_family_bytes']},indent=2))
    print('TOP',[(row['family'][:100],row['physical_bodies'],row['unique_executable_bytes']) for row in repeated[:6]])


if __name__=='__main__':main()
