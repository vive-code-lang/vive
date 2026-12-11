"""Replay both sides of a cloned ordered iterator and every remaining length."""
from itertools import product
from pathlib import Path
import json
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from core.tests.integration.reference_cases import Call, check_calls

MAX = (1 << 64) - 1


def run(args, text=None):
    p = subprocess.run(list(map(str, args)), input=text, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError((args, p.stderr[-1600:], p.stdout[-400:]))
    return p.stdout


def cases():
    rows = set()
    for n in (0, 1, 2, 3, 4, 8, 9, 10, 16, 31, 64, 127):
        ordered = bytes((37*i+19) % 256 for i in range(n))
        shuffled = list(ordered)
        random.Random(130+n).shuffle(shuffled)
        for keys in {ordered, ordered[::-1], bytes(shuffled)}:
            plans = {bytes((i * 3 + i // 4) % 4 for i in range(2*n+5)),
                     bytes([0])*(n+3), bytes([1])*(n+3), bytes([2])*(n+3),
                     bytes([3])*(n+3), b'', bytes((0,1,2,3,1,0,3,2))}
            if n < 4:
                plans.update(bytes(xs) for xs in product(range(4), repeat=3))
            for plan in plans:
                for fork in {0, min(1,len(plan)), len(plan)//2, max(0,len(plan)-1), len(plan)}:
                    for mode in (0,1):
                        rows.add((mode, fork, -1, keys, plan))
    return sorted(rows)


def tape(rows):
    return ''.join(f"{mode} {fork} {deny} {keys.hex() or '-'} {ops.hex() or '-'}\n"
                   for mode,fork,deny,keys,ops in rows)


def subjects(out, projections):
    if not projections:
        return [HERE/"map.vive", HERE/"set.vive"]
    template = (HERE/"projection.vive.in").read_text()
    programs = []
    for entry, group, marker, shift in [("map_trace","keys","BTreeKeys",16), ("set_trace","values","BTreeValues",32)]:
        source = out/(group+".vive")
        body = template
        for key, value in [("ENTRY",entry),("GROUP",group),("MARKER",marker),("SHIFT",str(shift)),
                           ("WORD_MAP",os.path.relpath(HERE/"word_map.vive",out))]:
            body = body.replace("@"+key+"@",value)
        source.write_text(body)
        programs.append(source)
    return programs


def grade(core, out, projections=False):
    out.mkdir()
    rust = os.environ["RUSTC"]
    version = run([rust, "--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    run([rust, "--edition=2021", "-O", HERE/"stock.rs", "-o", out/"stock"])
    bins = core/".lake/build/bin"
    units = []
    checks = []
    programs = subjects(out, projections)
    for kind,source in zip(("map","set"), programs, strict=True):
        checks.append(run([bins/"vive","check",source]).strip())
        entry = kind+"_trace"
        unit = out/(entry+".c")
        unit.write_text(run([bins/"nativeC","export",source,entry,"vive_"+entry]))
        units.append(unit)
    for label, flags in [("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        run([os.environ["CC"],*flags,"-std=c11","-I",core/"runtime","-include",HERE/"trace.h",
             *units,HERE/"caller.c","-o",out/label])
    ordinary = cases()
    pilot = run([out/"release"],tape(ordinary)).splitlines()
    assert len(pilot) == len(ordinary)
    refused = []
    for i,(row,line) in enumerate(zip(ordinary,pilot,strict=True)):
        mode,fork,_,keys,plan = row
        if i % 73 and not (len(keys) in (0,1,9,31) and
                plan==bytes((0,1,2,3,1,0,3,2)) and fork in (0,3,len(plan))):
            continue
        refused.extend((mode,fork,deny,keys,plan) for deny in range(int(line.split()[2])))
    rows = ordinary+refused
    data = tape(rows)
    (out/"cases.txt").write_text(data)
    oracle_data = tape([(mode+2,fork,deny,keys,plan) for mode,fork,deny,keys,plan in rows]) if projections else data
    stock = run([out/"stock"],oracle_data).splitlines()
    native = run([out/"release"],data).splitlines()
    fatal = run([out/"fatal"],data).splitlines()
    assert len(rows) == len(stock) == len(native) and native == fatal
    for name,lines in [("rust",stock),("release",native),("fatal",fatal)]:
        (out/(name+".tsv")).write_text("\n".join(lines)+"\n")
    calls = [[], []]
    denied_clones = [0,0]
    refused_builds = 0
    held_cases = 0
    with (out/"reference.tsv").open("w") as stream:
        for i,(row,line,gold) in enumerate(zip(rows,native,stock,strict=True)):
            mode,fork,deny,keys,plan = row
            ok,written,attempts,hex_output = line.split()
            result = bytes.fromhex(hex_output)
            if ok == "1":
                cloned = int.from_bytes(result[:8],"little")
                assert cloned in (0,1) and int(written) == len(result)
                assert hex_output == gold.split()[1-cloned], (i,row,line,gold)
                if cloned == 0:
                    assert deny >= 0
                    denied_clones[mode] += 1
            else:
                assert deny >= 0 and int(written)==MAX and result == bytes([165])*len(result), (i,row,line)
                refused_builds += 1
            if (i%59==0 and len(keys)<=31) or (deny>=0 and len(keys)<=9 and i%7==0) or (i%357==0 and len(keys)==64):
                print(mode,fork,deny+1,ok,written,attempts,len(keys),len(plan),*keys,*plan,*result,file=stream)
                entry = ("map_trace", "set_trace")[mode]
                args = ("hex:" + keys.hex(), "hex:" + plan.hex(), fork, "hex:" + "a5" * len(result))
                calls[mode].append(Call(entry, args, int(written) if ok == "1" else None, after=result,
                                        attempts=int(attempts), deny=deny, fuel=10_000_000))
            held_cases += int(fork>0 and len(set(plan[fork:]))>=2)
    assert all(denied_clones) and refused_builds
    count = sum(len(check_calls(source.resolve(), samples, core))
                for source, samples in zip(programs, calls, strict=True))
    ref = f"{count} complete ordered iterator frames"
    invalid = HERE/("projected-wrong-owner.vive" if projections else "incompatible-owner.vive")
    negative = {}
    for route,args in [("check",[bins/"vive","check",invalid]),
                       ("reference",[bins/"nativeC","reference",invalid,"wrong"]),
                       ("export",[bins/"nativeC","export",invalid,"wrong","vive_invalid_iter"])]:
        z=subprocess.run(args,text=True,capture_output=True)
        diag=(z.stderr or z.stdout).strip()
        assert z.returncode==1 and "different view" in diag, (route,diag)
        negative[route]=diag
    q=dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).strip(),issuer=run(["git","-C",core,"rev-parse","HEAD"]).strip(),
           surfaces=["keys","values"] if projections else ["map","set"],rust=version,checked=checks,ordinary=len(ordinary),forced=len(refused),refused_before_traversal=refused_builds,
           clone_failure_recovered=denied_clones,reference=ref,mixed_postfork_histories=held_cases,wrong_owner=negative)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print(json.dumps(q))


if __name__=="__main__":
    grade(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),"--projections" in sys.argv[3:])
