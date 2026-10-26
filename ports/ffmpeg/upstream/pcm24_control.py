"""Isolate the effect of SDK memcpy macro expansion on both registered PCM24 maps."""

import argparse
import csv
import ctypes as ct
import itertools
import json
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from pcm24_bench import driver, text_size
from pcm24_build import CORE, ENTRIES, OUT, PORT, configured
from pcm24_upstream_check import all_codes, pipes
from reference import REVISION
from y4m_build import ffmpeg_link

ROLES = ("stock","original","direct")


def compile_control(builds, scratch):
    archive = scratch/"libvive_pcm24_direct.a"
    link = ffmpeg_link(builds/"vive")
    cc = link[0]
    objs, remarks = [], {}
    for name in ENTRIES:
        original = (builds/"link"/(name+".c")).read_text()
        assert original.count("    memcpy(") == 1, name
        source, obj = scratch/(name+".c"), scratch/(name+".o")
        source.write_text(original.replace("    memcpy(", "    (memcpy)("))
        flags = ["-std=c11","-O3","-fPIC","-I",str(CORE/"runtime")]
        run = subprocess.run([cc,*flags,"-Rpass=loop-vectorize","-Rpass-analysis=loop-vectorize",
                              "-c",source,"-o",obj],check=True,capture_output=True,text=True)
        remarks[name] = [ln.split("remark: ",1)[1] for ln in run.stderr.splitlines()
                         if "remark: " in ln]
        objs.append(obj)
    subprocess.run(["ar","rcs",archive,*objs],check=True)
    # Preserve FFmpeg itself and every library/object except the two checked maps.
    target = scratch/"ffmpeg"
    link[link.index("ffmpeg_g")] = str(target)
    link[link.index("-lvive_pcm24")] = str(archive)
    subprocess.run(link,cwd=builds/"vive",check=True)
    lib = scratch/"direct.so"
    subprocess.run([cc,"-shared",*objs,"-o",lib],check=True)
    metadata = {"compiler":subprocess.check_output([cc,"--version"],text=True).splitlines()[0],
                "compile_flags":["-std=c11","-O3","-fPIC","-I$VIVE_ROOT/core/runtime"],
                "only_generated_change":"one memcpy call per emitted source becomes (memcpy)(...), preserving bounds, alias, divisibility and result checks",
                "vectorizer_diagnostics":remarks,"text_bytes":{o.name:text_size(o) for o in objs}}
    return archive, lib, metadata


def rejected_ranges(lib):
    loaded = ct.CDLL(str(lib))
    observed = []
    for name,istep,ostep in (("decode_s24be",3,4),("encode_s24be",4,3)):
        fn = getattr(loaded,"vive_"+name)
        fn.argtypes = [ct.c_void_p,ct.c_size_t,ct.c_void_p,ct.c_size_t,ct.POINTER(ct.c_uint64)]
        fn.restype = ct.c_bool
        for label, count, cap, overlap in (
                ("partial sample",istep-1,ostep,False),("short destination",istep,ostep-1,False),
                ("aliased input/output",istep,ostep,True)):
            src, dst = ct.create_string_buffer(b"S"*12,12), ct.create_string_buffer(b"D"*12,12)
            result = ct.c_uint64(0xdecafbad)
            target = src if overlap else dst
            assert not fn(src,count,target,cap,ct.byref(result)) and result.value==0xdecafbad
            assert src.raw==b"S"*12 and dst.raw==b"D"*12
            observed.append([name,label])
        out = ct.c_uint64(0xdecafbad)
        assert fn(None,0,None,0,ct.byref(out)) and out.value==0
    return observed


def timed(builds, direct, out, cycles, blocks):
    if blocks<6 or blocks%6 or cycles<1:
        raise ValueError("each of six program orders must be repeated equally")
    rng = random.Random(20261027)
    cases = [(op,n) for op in ("encode","decode") for n in (160,4096)]
    orders={}
    for key in cases:
        schedule = list(itertools.permutations(ROLES))*(blocks//6)
        rng.shuffle(schedule);orders[key]=schedule
    with tempfile.TemporaryDirectory(prefix="vive-pcm24-triples-") as tmp:
        f=Path(tmp)
        programs={"stock":driver(builds/"stock",f), "original":driver(builds/"vive",f),
                  "direct":driver(builds/"vive",f,"direct",direct)}
        rows=[]
        for block in range(blocks):
            rng.shuffle(cases)
            for op,n in cases:
                for rank,role in enumerate(orders[op,n][block]):
                    ns,calls,checked = map(int,subprocess.check_output(
                        [programs[role],op,str(n),str(cycles)],text=True).split())
                    assert checked == 327680 and calls*n==checked*cycles
                    rows.append((block,rank,op,n,role,ns,calls,checked))
    with (out/"upstream-memcpy-timings.tsv").open("w") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(("block","order","direction","samples_per_packet","program","total_ns","calls","verified_samples"))
        w.writerows(rows)
    stats=[]
    for op,n in sorted(cases):
        by={i:{r[4]:r[5]/r[6] for r in rows if r[0]==i and (r[2],r[3])==(op,n)} for i in range(blocks)}
        rates={}
        for numerator,denominator in (("original","stock"),("direct","stock"),("direct","original")):
            ratios=[v[numerator]/v[denominator] for v in by.values()]
            lo,mid,hi=statistics.quantiles(ratios,method="inclusive")
            rates[numerator+"_over_"+denominator]={"median":mid,"p25":lo,"p75":hi}
        stats.append({"direction":op,"samples_per_packet":n,"median_ns_per_call":{
            role:statistics.median(v[role] for v in by.values()) for role in ROLES},"paired":rates})
    return {"triples_per_case":blocks,"program_orders":"six permutations equally, seeded shuffled",
            "seed":20261027,"raw_samples":len(rows),"cycles":cycles,"summary":stats}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--builds",type=Path,default=OUT)
    p.add_argument("--control",type=Path,default=OUT/"direct-control")
    p.add_argument("--out",type=Path,default=PORT/"results/pcm24")
    p.add_argument("--stage",choices=("check","time","both"),default="both")
    p.add_argument("--blocks",type=int,default=18)
    p.add_argument("--cycles",type=int,default=12)
    a=p.parse_args()
    builds, control, out = a.builds.resolve(),a.control.resolve(),a.out.resolve()
    control.mkdir(parents=True,exist_ok=True);out.mkdir(parents=True,exist_ok=True)
    archive = control/"libvive_pcm24_direct.a"
    if a.stage in ("check","both"):
        archive,lib,meta=compile_control(builds,control)
        assert configured(control/"ffmpeg")==configured(builds/"vive/ffmpeg")
        with tempfile.TemporaryDirectory(prefix="vive-pcm24-domain-") as tmp:
            cohort=(builds/"stock",builds/"vive",control)
            meta.update({"ffmpeg_revision":REVISION,"full_domain":all_codes(cohort,Path(tmp)),
                         "partial_pipe_cases":pipes((builds/"stock",control)),
                         "checked_refusals":rejected_ranges(lib)})
        (out/"upstream-memcpy-check.json").write_text(json.dumps(meta,indent=2)+"\n")
        print("Direct-call registered FFmpeg matches all 24-bit codes in both directions and checked refusals.")
    if a.stage in ("time","both"):
        summary=timed(builds,archive,out,a.cycles,a.blocks)
        (out/"upstream-memcpy-benchmark.json").write_text(json.dumps(summary,indent=2)+"\n")
        print(f"{summary['raw_samples']} three-way AVCodec observations")


if __name__ == "__main__":
    main()
