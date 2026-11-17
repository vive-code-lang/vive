"""Compare demux timestamp shifts, discontinuities and dropped timestamps to FFmpeg 8.1.1."""
import argparse
import ctypes
import itertools
from pathlib import Path
import shlex
import subprocess
import tempfile
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
NOPTS = -(1 << 63)

# Link only the active private function from the unchanged upstream TU. The
# compiler's ordinary dead stripping removes unrelated command entry points.
SHIM = r"""
void compare_timestamp(const int64_t *args, int64_t *out);
void compare_timestamp(const int64_t *args, int64_t *out)
{
    AVInputFormat format = {.flags = args[6] ? AVFMT_TS_DISCONT : 0};
    AVFormatContext context = {.iformat = &format};
    Demuxer d = {.f.ctx=&context, .ts_offset_discont=args[2], .last_ts=args[10]};
    AVCodecParameters par = {.codec_type=args[3]};
    AVStream stream = {.pts_wrap_bits=args[7], .id=11};
    DemuxStream ds = {.ist.par=&par, .ist.st=&stream, .next_dts=args[8], .dts=args[9]};
    AVPacket pkt = {.pts=args[0], .dts=args[1], .time_base={1,args[11]}};
    av_log_set_level(AV_LOG_QUIET);
    copy_ts=args[4];
    ts_discontinuity_process(&d, &ds.ist, &pkt);
    out[0]=pkt.pts; out[1]=pkt.dts; out[2]=d.ts_offset_discont; out[3]=d.last_ts;
}
int copy_ts;
float dts_delta_threshold = 0.4f, dts_error_threshold = 1.2f;
"""


def run(native, stock, folder):
    source = HERE / "timestamps.vive"
    subprocess.run([native, "export-many", source, folder, "ffmpeg_demux_order", "vive_ffmpeg_demux_order",
                    "--trust-foreign-module", source], check=True)
    original = (stock / "src/fftools/ffmpeg_demux.c").resolve()
    core_c = folder / "vive_ffmpeg_demux_order.c"
    # Compiling two audit shims once permits each randomized case to run in process.
    library = {}
    for tag in ("original", "checked"):
        code = original.read_text()
        if tag == "checked":
            # Use the exact registered adapter, including its common signature and untouched closing braces.
            unit = folder / "fftools/ffmpeg_demux.c"
            unit.parent.mkdir(exist_ok=True)
            unit.write_bytes(original.read_bytes())
            subprocess.run(["git","apply", HERE / "ffmpeg.patch"], cwd=folder, check=True)
            code = unit.read_text()
        shim = folder / (tag + ".c")
        shim.write_text(code + "\n" + SHIM)
        output = folder / (tag + ".so")
        recipe = subprocess.check_output(["make", "-snW", "src/fftools/ffmpeg_demux.c", "V=1", "fftools/ffmpeg_demux.o"], cwd=stock,text=True)
        obj = folder / (tag+".o")
        cmd, = [shlex.split(line) for line in recipe.splitlines() if " -o fftools/ffmpeg_demux.o " in line]
        cmd[1:1] = ["-ffunction-sections", "-fdata-sections", "-I"+str(HERE), "-I"+str(original.parent)]
        cmd[cmd.index("-o")+1]=str(obj);cmd[cmd.index("-MF")+1]=str(obj.with_suffix(".d"))
        cmd[cmd.index("-MT")+1]=str(obj);cmd[cmd.index("src/fftools/ffmpeg_demux.c")]=str(shim)
        subprocess.run(cmd,cwd=stock,check=True)
        # Export only the audit entry. This preserves the original private code
        # while discarding unused command functions and their unrelated callers.
        cc = cmd[0]
        if sys.platform == "darwin":
            flags = ["-dynamiclib","-Wl,-dead_strip","-Wl,-exported_symbol,_compare_timestamp"]
            link_fallback=["-Wl,-undefined,dynamic_lookup"]
        else:
            version=folder/"exports.map";version.write_text("{ global: compare_timestamp; local: *; };\n")
            flags=["-shared","-Wl,--gc-sections","-Wl,--version-script="+str(version)]
            link_fallback=[]
        objects=[obj]
        if tag == "checked":
            native_obj=folder/"checked-time.o"
            subprocess.run([cc,"-std=c11","-O2","-fPIC","-ffunction-sections","-I",CORE/"runtime","-c",core_c,"-o",native_obj],check=True)
            objects.append(native_obj)
        subprocess.run([cc,*flags,*objects,stock/"libavutil/libavutil.a",*link_fallback,"-lm","-o",output],check=True,cwd=stock)
        fn=ctypes.CDLL(str(output)).compare_timestamp
        fn.argtypes=[ctypes.POINTER(ctypes.c_int64),ctypes.POINTER(ctypes.c_int64)]
        fn.restype=None
        library[tag]=fn
    word=ctypes.c_int64
    rows=0
    for units,media,copy,discont,wrap,clocks,history in itertools.product(
        (1000,90000,1000000),(0,1,2),(0,1),(0,1),(3,33,64),
        ((NOPTS,NOPTS),(100,200),(400,0),(-2000,-2000),(-5000,7777),(80000,120000)),
        ((0,NOPTS,0,NOPTS),(100000,NOPTS,0,999000),(-500000,900000,1000000,0),(0,160,100,0))
    ):
        pts,dts=clocks;offset,nxt,prev,last=history
        a=(word*12)(pts,dts,offset,media,copy,0,discont,wrap,nxt,prev,last,units)
        b=(word*4)();c=(word*4)()
        library["original"](a,b);library["checked"](a,c)
        assert list(b)==list(c),(list(a),list(b),list(c))
        rows+=1
    return rows


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build",type=Path,required=True)
    parser.add_argument("--native-c",type=Path,default=CORE/".lake/build/bin/nativeC")
    options=parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        rows=run(options.native_c.resolve(),options.stock_build.resolve(),Path(temp))
    print(f"{rows} packet timestamp and discontinuity states matched the unchanged upstream function")
