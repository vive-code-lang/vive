"""Check both ordered results and each original move-only allocation identity."""
from pathlib import Path
import subprocess
from marks import digest, MASK


def tags(n, pivot, reverse, refused=False):
    ranks = range(1, 2*n, 2)
    partitions = [ranks] if refused else [[r for r in ranks if r<pivot], [r for r in ranks if r>=pivot]]
    if reverse and not refused:
        partitions.reverse()
    ordered = [pivot+3_000_000]
    h = 23 if refused else 7
    for value in (pivot,ordered[0]):
        h = (h*33 + value) & MASK
    for i, group in enumerate(partitions):
        if i:
            h = (h*33 + 0xfeed) & MASK
        for rank in group:
            ordered.extend((rank+1_000_000,rank+2_000_000))
            for v in (rank,rank+1_000_000,rank,rank+2_000_000):
                h = (h*33 + v) & MASK
    return h, ordered


def owner_histories(program, frames):
    def call(inputs):
        text = ''.join(' '.join(map(str, row))+'\n' for row in inputs)
        child = subprocess.run([program], input=text, capture_output=True, text=True, check=True)
        if child.stderr:
            raise ValueError((program, child.stderr))
        out = []
        for line in child.stdout.splitlines():
            ok, h, attempts, *rest = line.split()
            out.append((bool(int(ok)), int(h), int(attempts), [list(map(int, e.split(','))) for e in rest]))
        if len(out) != len(inputs):
            raise ValueError((program,'missing owner outcomes'))
        return out
    results = []
    for frame, baseline in zip(frames,call([(*f,-1) for f in frames]),strict=True):
        n, q, _, rev = frame
        ok,h,calls,events = baseline
        success,order = tags(n,q,rev)
        if not ok or h!=success or [e[2] for e in events]!=order or any(e[1]!=8 for e in events):
            raise ValueError((program,frame,baseline,'successful owner order'))
        identities = {tag:attempt for attempt,_,tag in events}
        refused,restored = tags(n,q,rev,True)
        outcomes = []
        for denied,row in enumerate(call([(*frame,d) for d in range(calls+1)])):
            admitted,actual,attempts,releases = row
            if denied == calls:
                matches = row == baseline
            elif admitted:
                matches = actual==refused and attempts==denied+1 and releases==[[identities[tag],8,tag] for tag in restored]
            else:
                matches = actual==0 and attempts==denied+1 and sorted(releases)==sorted(e for e in events if e[0]<denied)
            if not matches:
                raise ValueError((program,frame,denied,row,'original live owners after refusal'))
            outcomes.append(dict(denied=denied,ok=admitted,digest=actual,attempts=attempts,owners=releases))
        results.append(dict(frame=frame,normal=baseline,attempts=outcomes))
    return results


def complete_frames(folder, kind, frames):
    tape = ''.join(' '.join(map(str, f))+'\n' for f in frames)
    wanted = [digest(kind,f[0],f[1],f[3]) for f in frames]
    for mode in ('pristine','outlined'):
        p = subprocess.run([folder / ('clang-'+mode)],input=tape,text=True,capture_output=True,check=True)
        if p.stderr or list(map(int,p.stdout.splitlines())) != wanted:
            raise ValueError((folder,mode,'two complete ordered maps'))
    return dict(frames=frames, digests=wanted, modes=['pristine','outlined'])


def static_refusals(folder, templates, work):
    import json
    import os
    source = folder / 'input/core/bench/btree-order/keys.vive'
    build = json.loads((folder / 'build.json').read_text())
    native = Path(next(cmd[0] for cmd in build['commands'] if Path(cmd[0]).name=='nativeC'))
    compiler = native.with_name('vive')
    reasons = {'borrowed-map':'live read span or reference','unsettled-upper':'has no implicit disposer',
               'private-directory':'is private to its module','aliased-vectors':'duplicate slot in call'}
    output = []
    for name, wanted in reasons.items():
        fixture = work / (name+'.vive')
        original = (templates / fixture.name).read_text().splitlines(keepends=True)
        fixture.write_text('import '+os.path.relpath(source,work)+'\n'+''.join(original[1:]))
        child = subprocess.run([compiler,'check',fixture],capture_output=True,text=True)
        if child.returncode != 1 or wanted not in child.stderr:
            raise ValueError((name,child.returncode,child.stderr))
        output.append(dict(name=name,exit=child.returncode,diagnostic=child.stderr.strip()))
    return output
