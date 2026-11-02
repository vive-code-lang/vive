"""Reapply the original ownership and page-movement hooks to issued historical C."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess

from check import tags
from marks import MASK
from products import SDK, SOURCE, git_files, issue

TRACE = '505f51692c3ebf7af7a81d2850342f9eada252e6'
PANEL_ROLES = dict(midpoint=['paged'], phases=['paged','packed64'], packed=['packed64'], directory=['ring','tiered'])


def prepare(args, role):
    root = args.cache / 'custody'
    exe = root / role / ('sanitizer' if args.sanitizer_cc else 'ordinary')
    if exe.is_file():
        return exe
    exe.parent.mkdir(parents=True,exist_ok=True)
    headers = root / 'headers'
    git_files(args.repo, SDK['historical'], ['core/runtime'], headers)
    git_files(args.repo, TRACE, ['core/bench/owned-vector/owner_trace.h'], headers)
    source = (args.products.resolve() / 'historical' / role / 'map-owner') if args.products else issue(args,'historical',role,'map-owner')
    hooks = SOURCE / 'custody' / role
    shutil.copyfile(source/'pristine.c',exe.parent/'unit.c')
    subprocess.run(['patch','-s','-p1','-i',hooks/'hooks.patch'],cwd=exe.parent,check=True)
    flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if args.sanitizer_cc else []
    subprocess.run([args.sanitizer_cc or args.cc,'-O2','-std=c11',*flags,'-I',headers/'core/runtime',
                    '-I',headers/'core/bench/owned-vector','-I',exe.parent,'-I',hooks,hooks/'host.c','-o',exe],check=True)
    return exe


def history():
    with gzip.open(SOURCE/'custody/history.json.gz','rt') as f:
        return {r['role']:r for r in json.load(f)}


def record(line):
    marks, ledger = line.split('|')
    ok, value, attempts, *events = ledger.split()
    return list(map(int,marks.split())), (bool(int(ok)),int(value),int(attempts),
                                          [tuple(map(int,e.split(','))) for e in events])


def run(args, role, archived):
    exe = prepare(args, role)
    base = archived['frames']
    if not args.full:
        base = [r for r in base if r['frame'] in ([9,9,2,1],[4096,4096,2,0])]
    results = []
    for reference in base:
        frame = reference['frame']
        n,q,_,reverse = frame
        start,end = reference['fields'][:2]
        if args.full:
            denied = list(range(start if n==4096 else 0,end+1))
        else:
            denied = sorted({end,min(start,end),max(0,end-1),0 if n==9 else start})
        tape = ''.join(' '.join(map(str,(*frame,d)))+'\n' for d in [-1,*denied])
        child = subprocess.run([exe],input=tape,text=True,capture_output=True,check=True)
        if child.stderr:
            raise ValueError((role,frame,child.stderr))
        baseline,*observations = map(record,child.stdout.splitlines())
        fields,(ok,value,attempts,owners) = baseline
        wanted, ordered = tags(n,q,reverse)
        if fields != reference['fields'] or not ok or value != wanted or value!=reference['digest'] or attempts!=end or [tag for _,_,tag in owners]!=ordered:
            raise ValueError((role,frame,'original page and owner baseline'))
        restored, initial = tags(n,q,reverse,True)
        identities = {tag:attempt for attempt,size,tag in owners if size==8}
        before = after = setup = releases = 0
        for d,(marks,outcome) in zip(denied,observations,strict=True):
            admitted,h,calls,events = outcome
            releases += len(events)
            if d==end:
                match = (marks,outcome)==baseline
            elif d<start:
                setup+=1
                match = marks[0]==MASK and not admitted and h==0 and calls==d+1 and sorted(events)==sorted(e for e in owners if e[0]<d)
            else:
                before += marks[2]==MASK
                after += marks[2]!=MASK
                match = marks[0]==start and marks[1]==calls==d+1 and admitted and h==restored and events==[(identities[tag],8,tag) for tag in initial]
            if not match:
                raise ValueError((role,frame,d,'owner identity and movement history'))
        results.append(dict(frame=frame,fields=fields,denials=denied,setup_refused=setup,
                            split_refused_before_move=before,split_refused_after_move=after,
                            owner_release_events=releases,digest=value))
    return dict(role=role,frames=results,histories=sum(len(r['denials']) for r in results))
