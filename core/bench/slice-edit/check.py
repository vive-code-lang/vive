"""Compare checked resident edits, original releases and physical refusals with Rust."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
SHARED=HERE.parent/"linked-extract"
sys.path.insert(0,str(SHARED))
from replay import run, tape, unpack


def check_private_callback(bins, runtime, out):
    root = out / "private-callback.vive"
    sibling = out / "sibling.vive"
    # Runtime lengths and split points keep the collision visible after Clang inlines the visitor.
    probe = HERE / "measure.vive"
    root.write_text(f"import {os.path.relpath(probe, out)}\nimport sibling.vive\n")
    objects = []
    for name in ("unused_resident", "edit_resident"):
        sibling.write_text(f"import storage\nprivate proc {name} in value:word ok = err =\n"
                           "  add value value 7\n  return ok\nend\n")
        unit = run([bins / "nativeC", "export", root, "edit_words", "vive_private_probe",
                    "--trust-foreign-module", probe])
        obj = out / (name + ".o")
        run([os.environ["CC"], "-O3", "-std=c11", "-I", runtime, "-x", "c", "-", "-c", "-o", obj], unit)
        objects.append(obj.read_bytes())
    assert objects[0] == objects[1], "A sibling's private name changed the compiled slice visitor"


def check(issuer,out):
    out.mkdir()
    bins=issuer/".lake/build/bin"
    src=HERE/"owners.vive"
    checked=run([bins/"vive","check",src]).strip()
    (out/"unit.c").write_text(run([bins/"nativeC","export",src,"edit_case","vive_edit_case"]))
    exes=[]
    for name,flags in [("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        exe=out/name
        run([os.environ["CC"],*flags,"-std=c11","-Dvive_extract_case=vive_edit_case",
             "-I",issuer/"runtime","-I",out,SHARED/"native.c","-o",exe])
        exes.append(exe)
    rustc=os.environ["RUSTC"]
    version=run([rustc,"--version"]).strip()
    assert version.startswith("rustc 1.88.0 ")
    stock=out/"stock"
    run([rustc,"--edition=2024","-O",HERE/"stock.rs","-o",stock])

    def native(rows):
        a,b=[run([exe],tape(rows)) for exe in exes]
        assert a==b
        return [unpack(line) for line in a.splitlines()]

    def reference_image(lines):
        for line in run([stock],tape(lines)).splitlines():
            a,b=line.split("|")
            yield list(map(int,a.split())),list(map(int,b.split()))

    lengths=(0,1,2,5,8,12,16)
    samples=[(n,n+1,0,0,0,-1) for n in lengths]
    base={row[0]:answer for row,answer in zip(samples,native(samples),strict=True)}
    cases=[]
    for n in lengths:
        for cut in sorted({0,n//2,n,n+1}):
            for mode in range(12):
                indices=sorted({0,1,n//2,n,n+1,2**64-1}) if mode//2 in (2,5) else [0]
                for i in indices:
                    for policy in (0,1,2,256,257,258):
                        cases.append((n,cut,mode,i,policy))
    stats=dict(normal=0,resident_visits=0,replacements=0,refusals=0,physical_edit_denials=0,
               physical_setup_denials=0,original_releases=0)
    references=[]
    denied=[]
    with (out/"histories.tsv").open("w") as raw:
        for start in range(0,len(cases),192):
            batch=cases[start:start+192]
            for j,(c,(frame,events),(expected,releases)) in enumerate(zip(batch,native([(*c,-1) for c in batch]),
                    reference_image([(*c,0) for c in batch]),strict=True),start):
                n,cut,mode,i,policy=c
                attempts,ok,*image=frame
                assert ok and image==expected and [head for _,head in events]==releases,(c,image,expected,events,releases)
                seen=image[1]
                setup=base[n][0][0]
                assert attempts==setup+(seen if policy>>8 else 0),(c,attempts,setup,seen)
                assert sorted(head for _,head in events if head<=n)==list(range(1,n+1))
                stats["normal"]+=1
                stats["resident_visits"]+=seen
                stats["replacements"]+=seen if policy>>8 else 0
                stats["refusals"]+=1-image[0]
                stats["original_releases"]+=n
                print(*c,-1,*frame,events,file=raw)
                if j%97==0:references.append((*c,999,1,len(image),*image))
                if seen and policy==256 and n in (5,12) and (mode//2 in (3,4) or i<=1):
                    for visit in sorted({1,seen}):denied.append((c,setup+visit-1,visit))
        for start in range(0,len(denied),192):
            batch=denied[start:start+192]
            for j,((c,at,visit),(frame,events),(expected,releases)) in enumerate(zip(batch,
                    native([(*c,at) for c,at,_ in batch]),reference_image([(*c,visit) for c,_,visit in batch]),strict=True),start):
                assert frame==[at+1,1,*expected] and [v for _,v in events]==releases,(c,at,frame,expected)
                stats["physical_edit_denials"]+=1
                print(*c,at,*frame,events,file=raw)
                if j%13==0:references.append((*c,at,1,len(expected),*expected))
        for n in (1,5,12):
            c=(n,0,7,0,256)
            (baseline,originals)=base[n]
            for at,(frame,events) in enumerate(native([(*c,at) for at in range(baseline[0])])):
                assert frame==[at+1,0] and sorted(events)==sorted(e for e in originals if e[0]<at)
                stats["physical_setup_denials"]+=1
                print(*c,at,*frame,events,file=raw)
                references.append((*c,at,0,0))
    rt=out/"reference.tsv";rt.write_text(tape(references))
    answer=run(["lean","--run",SHARED/"Reference.lean",src,rt,"edit_case"])
    stats["reference"]=int(answer.split()[0])
    assert stats["reference"]==len(references)
    fault=HERE/"exception.vive"
    (out/"fault.c").write_text(run([bins/"nativeC","export",fault,"fault_case","vive_fault_case"]))
    stats["fault_reference"]=run(["lean","--run",HERE/"Fault.lean",fault]).strip().splitlines()
    fault_rows=[]
    for name,flags in [("release",["-O3"]),("fatal",["-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all"])]:
        exe=out/("fault-"+name)
        run([os.environ["CC"],*flags,"-std=c11","-I",issuer/"runtime","-I",out,HERE/"exception_host.c","-o",exe])
        fault_rows.append(run([exe]).splitlines())
    assert fault_rows[0]==fault_rows[1]
    stats["native_fault_and_both_ordinary_exits"]=fault_rows[0]
    check_private_callback(bins, issuer / "runtime", out)
    errors={}
    expected_errors={"discard":"stay live on both exits","foreign":"ordinary checked resident procedure",
                     "outside":"expected an exclusive slice parameter","shared":"has a live read span or reference"}
    for stem,diagnostic in expected_errors.items():
        file=HERE/"rejected"/(stem+".vive")
        for tool,args in [("vive",["check",file]),("nativeC",["export",file,"wrong","vive_wrong"])]:
            p=subprocess.run([bins/tool,*args],text=True,capture_output=True)
            assert p.returncode==1 and diagnostic in p.stderr,(stem,tool,p.stderr)
            errors[stem+"/"+tool]=p.stderr.strip()
            (out/(stem+"-"+tool+".stderr")).write_text(p.stderr)
    stats.update(rejections=errors,checker=checked,rust=version,source=run(["git","-C",HERE,"rev-parse","HEAD"]).strip(),
                 issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).strip())
    (out/"qualification.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(stats,flush=True)

if __name__=="__main__":
    check(*map(Path,sys.argv[1:]))
