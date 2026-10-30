"""Follow each original resident and each separately allocated projected key."""
import argparse
import itertools
import json
import os
from collections import Counter
from pathlib import Path

from check_owners import reference_fixture
from check_words import CORE, HERE, run

NO_DENIAL = (1 << 32) - 1


def tape(cases):
    return ''.join(' '.join(map(str, row))+'\n' for row in cases)


def emit(out, issuer, entry):
    src = HERE/'owners.vive'
    exported = run([issuer/'.lake/build/bin/nativeC', 'export', src, entry,
                    'vive_cached_sort', '--trust-foreign-module', src])
    (out/'unit.c').write_text(exported)
    programs = []
    for name, flags in [('release', ['-O3', '-march=x86-64-v3']),
                        ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        program = out/name
        run([os.environ['CC'], '-std=c11', *flags, '-I', out, '-I', issuer/'runtime',
             HERE/'cached_owner_host.c', '-o', program])
        programs.append(program)
    return programs


def observe(line):
    header, projections, original, tickets, settlements = line.split('|')
    digest, begin, attempts = map(int, header.split())
    def events(field):
        return [tuple(map(int, item.split(':'))) for item in field.split()]
    residents = events(original)
    keys = events(tickets)
    assert len({attempt for attempt, _ in residents + keys}) == len(residents) + len(keys)
    return digest, begin, attempts, list(map(int, projections.split())), residents, keys, list(map(int,settlements.split()))


def native(programs, rows, out, name):
    data = tape(rows)
    (out/(name+'-input.tsv')).write_text(data)
    release, fatal = [run([p], data) for p in programs]
    assert release == fatal
    (out/(name+'-native.tsv')).write_text(release)
    return list(map(observe, release.splitlines()))


def verify(case, result, success, expected, explicit):
    n, cut, right, _, _, block = case
    digest, begin, attempts, calls, residents, tickets, settlements = result
    ids = [id for _, id in reversed(residents)]
    ticket_ids = [id for _, id in tickets]
    assert sorted(settlements) == (sorted(ticket_ids) if explicit else []), case
    assert ids == expected and sorted(ids) == list(range(1,n+1)), case
    assert len(calls) == len(set(calls)) and len(ticket_ids) == len(set(ticket_ids)), case
    selected = list(range(cut+1,n+1) if right else range(1,cut+1)) if cut<=n else []
    assert calls == selected[:len(calls)] and all(id in calls and id != block for id in ticket_ids), case
    if success:
        assert calls == (selected if len(selected)>1 else [])
        assert sorted(ticket_ids) == sorted(calls)
    else:
        assert ids == list(range(1,n+1))
        assert sorted(ticket_ids) in (sorted(calls), sorted(calls[:-1]))
    h = 7 + int(success)
    for id in reversed(ids):
        h = (h*33 + id) % (1<<64)
    assert digest == h
    return len(calls), len(tickets)


def reference(out, src, rows, name, denied=False):
    source = reference_fixture(src, out)
    path = out/(name+'.tsv')
    path.write_text(tape(rows))
    return run(['lean', '--run', HERE/'Reference.lean', source, path, *(['deny'] if denied else [])]).strip()


def qualify(issuer, out, explicit):
    out.mkdir()
    src = HERE/'owners.vive'
    entry = 'settled_cached_residents' if explicit else 'cached_residents'
    programs = emit(out, issuer, entry)
    rust = os.environ['RUSTC']
    version = run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    stock = out/'stock'
    run([rust,'--edition=2021','-Copt-level=3',HERE/'owner_stock.rs','-o',stock])
    cases = []
    for n in (0,1,2,7,17,33,65,127):
        axes = (sorted({0,1,n//2,n,n+1}), (0,1), range(5), (0,1), sorted({0,1,n//2+1,n,n+1}))
        cases.extend((n,*fields) for fields in itertools.product(*axes))
    gold = run([stock,'cached'],tape(cases))
    (out/'rust.tsv').write_text(gold)
    observations = native(programs,[(*row,NO_DENIAL) for row in cases],out,'ordinary')
    stats = Counter()
    denied_cases = []
    refused_settlements = []
    ordinary_refs = []
    for case, result, oracle in zip(cases, observations, gold.splitlines(), strict=True):
        output, projected, dropped = oracle.split('|')
        success, *ids = map(int, output.split())
        calls, keys = verify(case,result,success,ids,explicit)
        assert result[3] == list(map(int,projected.split()))
        assert sorted(id for _,id in result[5]) == sorted(map(int,dropped.split()))
        n,cut,right,shape,rev,block = case
        stats.update(histories=1, sorted=success, invalid_cut=cut>n, projection_refusals=not success and cut<=n,
                     original_owner_observations=n, projection_calls=calls, projected_key_drops=keys)
        if n in (2,7,17) and cut==n and not right and shape in (2,4) and block in (0,n//2+1):
            ordinary_refs.append((entry,*case,1,result[0]))
        if n in (7,33) and shape in (0,2,4) and (cut,right) in ((n,0),(n//2,1)) and block==0:
            denied_cases.extend((*case,offset) for offset in range(result[2]))
        if explicit and n in (7,33,127) and shape in (0,2,4) and block==0 and len(result[3])>1:
            called=result[3]
            for id in {called[0],called[len(called)//2],called[-1]}:
                refused_settlements.append((*case[:-1],4096+id,NO_DENIAL))
    failed = native(programs,denied_cases,out,'denied')
    denied_refs = []
    after_projection = set()
    for row, result in zip(denied_cases, failed, strict=True):
        *case, offset = row
        n,cut,right,shape,rev,_ = case
        m = n-cut if right else cut
        calls, keys = verify(case,result,False,list(range(1,n+1)),explicit)
        assert result[2] == offset+1
        if not calls: stage='cache_backing'
        elif calls != keys: stage='owning_key'
        else:
            stage='sort_storage'
            assert keys == m
            after_projection.add(offset-m)
        stats.update(denials=1, denied_original_owners=n, denied_projections=calls, denied_key_drops=keys)
        stats['denied_'+stage] += 1
        if n==7 and cut==n and not right and shape==2 and rev==0:
            denied_refs.append((entry,*case,result[1]+offset,1,result[0]))
    assert stats['denied_cache_backing'] and stats['denied_owning_key'] and stats['denied_sort_storage']
    if explicit:
        observed=native(programs,refused_settlements,out,'settlement-refusal')
        for row,result in zip(refused_settlements,observed,strict=True):
            *case,_=row
            n,cut,right,shape,rev,block=case
            calls,keys=verify(case,result,False,list(range(1,n+1)),True)
            assert calls==keys and block-4096 in result[6]
            stats.update(settlement_refusals=1, keys_settled_on_refusal=keys, settlement_original_owners=n)
            stats['refusals_with_later_settlements']+=result[6][-1]!=block-4096
            if n==7 and cut==n and not right and shape==2 and not rev:
                ordinary_refs.append((entry,*case,1,result[0]))
        assert stats['refusals_with_later_settlements']
    facts = dict(stats, explicit_settlement=explicit, after_projection_offsets=sorted(after_projection), source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),
                 rust=version, reference=reference(out,src,ordinary_refs,'reference'),
                 denied_reference=reference(out,src,denied_refs,'reference-denied',True))
    (out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n')
    print(json.dumps(facts), flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--issuer',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--settled',action='store_true')
    args=parser.parse_args()
    qualify(args.issuer,args.out,args.settled)
