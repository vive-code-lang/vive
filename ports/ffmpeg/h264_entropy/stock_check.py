"""Compare checked residuals inside the pinned FFmpeg decoder without modifying its checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from check import CORE, build, Writer, cases, fixture_lines
from generate_tables import PIN

def run(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)

def dry_command(build, source, target, marker):
    lines=subprocess.check_output(["make","-sn","-W",str(source),"V=1",target],cwd=build,text=True).splitlines()
    line,=(shlex.split(line) for line in lines if marker in line)
    return line

def traced_source(source):
    start=source.index("static int decode_residual(")
    stop=source.index("static av_always_inline",start)
    body=source[start:stop]
    anchor="    int level[16];"
    body=body.replace(anchor, anchor + """
    const int observation_start = get_bits_count(gb);
    const int observation_context = max_coeff == 4 ? -1 : max_coeff == 8 ? -2 :
        pred_non_zero_count(h, sl, n >= LUMA_DC_BLOCK_INDEX ? (n - LUMA_DC_BLOCK_INDEX) * 16 : n);
    const uint8_t *const observation_scan = scantable;
    int32_t observation_values[16] = {0};""",1)
    observe="entropy_observe(gb->buffer, observation_start, get_bits_count(gb), observation_context, max_coeff, total_coeff, observation_values);"
    before="    if(total_coeff==0)\n        return 0;"
    assert before in body and body.count("\n    return 0;\n}")==1
    body=body.replace(before,f"    if(total_coeff==0) {{\n        {observe}\n        return 0;\n    }}")
    body=body.replace("\n    return 0;\n}",f"\n    {observe}\n    return 0;\n}}")
    # Observe the value at the exact scan index where stock's STORE_BLOCK
    # writes it. Neither its level decoder nor its bit reader is replaced.
    rx=r"\(\(type\*\)block\)\[\*scantable\]\s*=\s*[^;]*?level\[(0|i)\][^;]*;"
    body,n=re.subn(rx,lambda m:f"observation_values[scantable - observation_scan] = level[{m[1]}]; "+m[0],body)
    if n!=6: raise ValueError(f"expected six pinned stock assignment sites, got {n}")
    proto="void entropy_observe(const uint8_t *, int, int, int, int, int, const int32_t [16]);\n"
    return source[:start]+proto+body+source[stop:]

def instrument(build_dir, out, runtime):
    source=(build_dir/"src").resolve()
    upstream=source/"libavcodec/h264_cavlc.c"
    version=subprocess.check_output([build_dir/"ffmpeg","-version"],text=True).splitlines()[0]
    if not version.startswith("ffmpeg version 8.1.1 "):
        raise ValueError(f"requires the project's pinned FFmpeg 8.1.1, found {version}")
    private=out/"stock_observed.c"
    private.write_text(traced_source(upstream.read_text())+'\n#include "synthetic.inc"\n')
    obj=out/"stock_observed.o"
    cmd=dry_command(build_dir,upstream,"libavcodec/h264_cavlc.o"," -o libavcodec/h264_cavlc.o ")
    # Replace only paths for the emitted private object and its dependency
    # file. Preserve pinned source/build flags, and leave the stock tree untouched.
    cmd[cmd.index("-MF")+1]=str(out/"stock_observed.d")
    cmd[cmd.index("-MT")+1]=str(obj)
    cmd[cmd.index("-o")+1]=str(obj)
    cmd[cmd.index("src/libavcodec/h264_cavlc.c")]=str(private)
    run([*cmd,"-I",str(source/"libavcodec"),"-I",str(HERE)],cwd=build_dir)
    link=dry_command(build_dir,"libavcodec/libavcodec.a","ffmpeg_g"," -o ffmpeg_g ")
    cc=link[0]
    checked=out/"checked.o"; observer=out/"observe.o"
    run([cc,"-std=c11","-O2","-I",str(runtime),"-c",str(out/"h264_cavlc.c"),"-o",str(checked)])
    run([cc,"-std=c11","-O2","-c",str(HERE/"observe.c"),"-o",str(observer)])
    exe=out/"ffmpeg-observed"
    link[link.index("-o")+1]=str(exe)
    at=link.index("-lavcodec")
    link[at:at]=[str(obj),str(checked),str(observer)]
    run(link,cwd=build_dir)
    driver=out/"synthetic.o"; oracle=out/"stock-synthetic"
    run([cc,"-std=c11","-O2","-c",str(HERE/"synthetic.c"),"-o",str(driver)])
    standalone=[x for x in link if not x.startswith("fftools/")]
    standalone[standalone.index("-o")+1]=str(oracle)
    standalone.insert(standalone.index(str(obj)),str(driver))
    run(standalone,cwd=build_dir)
    return exe,oracle,version

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    cli.add_argument("--runtime",type=Path,default=CORE/"runtime")
    cli.add_argument("--stock-build",type=Path,required=True,help="configured FFmpeg n8.1.1 tree with H.264")
    cli.add_argument("--out",type=Path,required=True)
    cli.add_argument("--stream",type=Path,action="append",help="Annex B input; may repeat")
    cli.add_argument("--cc",default="cc")
    args=cli.parse_args(); out=args.out.resolve(); out.mkdir(parents=True,exist_ok=True)
    ff=args.stock_build.resolve(); runtime=args.runtime.resolve()
    build(args.native.resolve(),runtime,out,args.cc)
    exe,oracle,version=instrument(ff,out,runtime)
    writer=Writer((ff/"src/libavcodec/h264_cavlc.c").read_text())
    vectors=list(cases(writer))
    env={**os.environ,"VIVE_CAVLC_COUNTS":str(out/"synthetic-counts.json")}
    proc=run([oracle],input=fixture_lines(vectors),text=True,capture_output=True,env=env)
    synthetic=json.loads((out/"synthetic-counts.json").read_text())
    if synthetic["blocks"] != len(vectors): raise AssertionError(proc.stderr)
    report={"upstream":PIN,"ffmpeg":version,"authored_stock_residuals":synthetic,"streams":[]}
    for i,stream in enumerate(args.stream or [HERE.parent/"results/h264-idct/streams/baseline.h264"]):
        args_ff=["-hide_banner","-loglevel","error","-nostdin","-threads","1","-f","h264","-i",str(stream),
                 "-map","0:v:0","-threads","1","-f","rawvideo","pipe:1"]
        reference=subprocess.check_output([ff/"ffmpeg",*args_ff])
        counts=out/f"capture-{i}.json"
        actual=subprocess.check_output([exe,*args_ff],env={**os.environ,"VIVE_CAVLC_COUNTS":str(counts)})
        if not reference or actual!=reference: raise AssertionError(f"decoded pixels differ for {stream}")
        result=json.loads(counts.read_text())
        if not result["nonempty"]: raise AssertionError(f"no coded CAVLC blocks in {stream}")
        report["streams"].append({"input":stream.name,"identical_decoded_bytes":len(actual),**result})
    (out/"stock-report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))

if __name__=="__main__": main()
