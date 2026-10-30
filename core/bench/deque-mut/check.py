"""Compare mutable deque visits with Rust, including original allocation identity."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SHARED = HERE.parent / 'linked-extract'
sys.path.insert(0, str(SHARED))
from replay import run, tape, unpack

WHOLE = (1 << 64) - 1


def visit_tape(ops):
    return sum(op << (4 * i) for i, op in enumerate(ops))


def check(issuer, out):
    out.mkdir()
    src = HERE / 'visits.vive'
    bins = issuer / '.lake/build/bin'
    checked = run([bins/'vive', 'check', src]).strip()
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', src, 'visit_case', 'vive_deque_visit']))
    programs = []
    for name, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        program = out/name
        run([os.environ['CC'], *flags, '-std=c11', '-DVIVE_OWNER_TRACE_CAPACITY=128',
             '-Dvive_extract_case=vive_deque_visit', '-I', issuer/'runtime', '-I', out, SHARED/'native.c', '-o', program])
        programs.append(program)
    rust = run([os.environ['RUSTC'], '--version']).strip()
    assert rust.startswith('rustc 1.88.0 ')
    stock = out/'stock'
    run([os.environ['RUSTC'], '--edition=2021', '-O', HERE/'stock.rs', '-o', stock])

    def native(rows):
        data = tape(rows)
        normal, fatal = [run([program], data) for program in programs]
        assert normal == fatal
        return [unpack(line) for line in normal.splitlines()]

    shapes = [(n, layout) for n in (0, 1, 2, 5, 8, 13, 16, 31) for layout in range(3)]
    base = dict(zip(shapes, native([(*s, WHOLE, 0, 0, -1) for s in shapes]), strict=True))
    visits = [[], [1], [2], [3], [4], [1]*16, [2]*16, [1, 2]*8, [3, 4]*8, [1, 4, 3, 2]*4]
    cases = []
    for n, layout in shapes:
        bounds = {(WHOLE, 0), (0, n), (0, 0), (n, n), (0, n//2), (n//2, n),
                  (n//3, n-n//3), (1, 0), (n+1, n+1), (0, WHOLE), (WHOLE-1, WHOLE)}
        cases.extend((n, layout, lo, hi, visit_tape(ops)) for lo, hi in sorted(bounds) for ops in visits)
    refs, denied_refs = [], []
    counts = dict(histories=0, original_residents=0, replacements=0, invalid_ranges=0,
                  edited_in_place=0, setup_refusals=0, replacement_refusals=0)
    with (out/'histories.tsv').open('w') as log:
        for begin in range(0, len(cases), 96):
            batch = cases[begin:begin+96]
            answers = run([stock], tape(batch)).splitlines()
            for j, (case, answer, (frame, drops)) in enumerate(zip(batch, answers, native([(*c,-1) for c in batch]), strict=True), begin):
                n, layout, lo, hi, operations = case
                attempts, ok, *image = frame
                assert ok and image == list(map(int, answer.split())), (case, frame, answer)
                base_frame, base_drops = base[n,layout]
                ids = {tag: attempt for attempt, tag in base_drops}
                visited = [v & 65535 for v in image if v >> 16 == 1]
                replaced = [tag for i, tag in enumerate(visited) if (operations >> (4*i)) & 15 >= 3]
                assert attempts == base_frame[0]+len(replaced) and len(set(visited)) == len(visited)
                assert drops[:len(replaced)] == [(ids[tag],tag) for tag in replaced]
                final = drops[len(replaced):]
                assert [tag for _,tag in final] == [v & 65535 for v in image if v >> 16 == 4]
                for ((old,tag), (now,_)) in zip(base_drops,final,strict=True):
                    assert (old != now) == (tag in replaced)
                counts['histories'] += 1
                counts['original_residents'] += n
                counts['replacements'] += len(replaced)
                counts['invalid_ranges'] += any(v>>16 == 3 for v in image)
                counts['edited_in_place'] += len(visited)-len(replaced)
                print(*case,-1,*frame,drops,file=log)
                if n <= 16 and j%29 == 0:refs.append((*case,999,ok,len(image),*image))
        for n, layout in (s for s in shapes if s[0] in (0, 1, 5, 16)):
            original, base_drops = base[n,layout]
            case = (n,layout,WHOLE,0,visit_tape([3,4]*8))
            for denied, (frame, events) in enumerate(native([(*case,i) for i in range(original[0])])):
                assert frame == [denied+1,0] and sorted(events) == sorted(e for e in base_drops if e[0] < denied)
                counts['setup_refusals'] += 1
                if denied in (0, original[0]-1):denied_refs.append((*case,denied,0,0))
            for lo,hi in [(WHOLE,0),(n//3,n-n//3)]:
                row=(n,layout,lo,hi,case[-1]); length=n if lo==WHOLE else hi-lo
                denied=native([(*row,original[0]+i) for i in range(length)])
                stops=native([(*row[:-1],row[-1] % (1 << (4*i)),-1) for i in range(length)])
                for i,((frame,drops),(prefix,expected_drops)) in enumerate(zip(denied,stops,strict=True)):
                    assert frame[0]==original[0]+i+1 and frame[1:]==prefix[1:] and drops==expected_drops
                    counts['replacement_refusals'] += 1
                    print(*row,original[0]+i,*frame,drops,file=log)
                    if n==5 and i in (0,length-1):denied_refs.append((*row,original[0]+i,1,len(frame)-2,*frame[2:]))
    for name,rows in [('reference',refs),('denied_reference',denied_refs)]:
        path=out/(name+'.tsv');path.write_text(tape(rows))
        reply=run(['lean','--run',SHARED/'Reference.lean',src,path,'visit_case']).strip()
        counts[name]=int(reply.split()[0]);assert counts[name]==len(rows)
    diagnostics = {}
    for entry, reason in [('discard','no implicit disposer'), ('reuse','not definitely live'),
                          ('live_read','live read span or reference')]:
        source = HERE/'rejected'/(entry+'.vive')
        for tool, args in [('vive',['check',source]),('nativeC',['export',source,entry,'rejected'])]:
            job=subprocess.run([bins/tool,*args],capture_output=True,text=True)
            assert job.returncode == 1 and reason in job.stderr,(entry,tool,job.stderr)
            (out/(entry+'-'+tool+'.stderr')).write_text(job.stderr)
            diagnostics[entry+'/'+tool]=job.stderr.strip()
    counts['rejections']=diagnostics
    counts.update(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),
                  issuer_checkout=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),rust=rust,checker=checked)
    (out/'qualification.json').write_text(json.dumps(counts,indent=2)+'\n')
    print(counts,flush=True)


if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
