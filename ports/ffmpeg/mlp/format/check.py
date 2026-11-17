"""Compare both registered lossless demuxers and their shared raw packet reader."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages import mlp_format, raw_demux
from upstream.registered_client import compile_recipe, registered_object, overlay, link_client
from upstream.native_probe import recipe


def binaries(stock, out, native):
    objects, archives = [], []
    for pkg in (mlp_format.package, raw_demux.package):
        rel = Path(pkg.caller + ".c")
        tree, link = out / pkg.feature, out / pkg.feature / "link"
        source = overlay(stock, tree, pkg)
        archives.append(pkg.library(link, native, compile_recipe(stock, rel)[0], CORE / "runtime"))
        flags = ["-DCONFIG_LIBVIVE_" + pkg.feature.upper().replace("-", "_") + "=1", "-I" + str(link)]
        objects.append(registered_object(stock, rel, source, tree / (rel.stem + ".o"), *flags))
        if pkg == mlp_format.package:
            fmt = (rel, source, flags)
    rel, source, flags = fmt
    for tag in ("stock", "surface"):
        new = tag == "surface"
        obj = registered_object(stock, rel, source if new else stock / "src" / rel, out / (tag + "-fault.o"),
                                "-Dffio_ensure_seekback=mlpf_test_seekback", *(flags if new else []))
        link_client(stock, HERE / "probe.c", out / (tag + "-probe"), [obj, *(objects[1:] if new else [])], archives if new else [])
        link_client(stock, PORT / "rawformat/demux/inspect.c", out / (tag + "-input"), objects if new else [], archives if new else [])
    for exe in ("ffmpeg", "ffprobe"):
        cmd = recipe(stock, "fftools/" + exe + ".o", exe + "_g")
        i = next(i for i, x in enumerate(cmd) if x.startswith("-lav"))
        cmd[i:i] = [*objects, *archives]
        cmd[cmd.index("-o") + 1] = out / exe
        subprocess.run(cmd, cwd=stock, check=True)


def probes():
    for tag in (0xba, 0xbb):
        major = b"\xd0\x05\0\0\xf8\x72\x6f" + bytes([tag,0,0])
        minor = b"\x90\x04" + bytes(6)
        for count in (0,1,2,49,50,51,98,99,100,101):
            for n in (0,7,8,15,16):
                good = bool(count and 1 + (count-1)*(1+n//8) >= 100)
                yield (major + minor*n)*count, (100*(tag==0xbb and good), 100*(tag==0xba and good))
        chain = (b"\0\4" + major[2:8])*100
        for n in range(9):
            yield chain[:len(chain)-n], (100*(tag==0xbb and not n), 100*(tag==0xba and not n))
        for prefix in (b"off", b"\0\4"+bytes(6), bytes(8)):
            yield prefix+chain, None
        for broken in (bytes(2),b"\xff\xff"):
            yield chain[:8]+broken+chain[10:], None


def paired_calls(out, args, inputs):
    wire = b"".join(struct.pack(">I",len(d))+d for d in inputs)
    outputs = [subprocess.run([out/(tag+"-probe"),*args],input=wire,capture_output=True,check=True).stdout.splitlines()
               for tag in ("stock","surface")]
    assert outputs[0] == outputs[1]
    return outputs[1]


def check(samples, out):
    tests = list(probes())
    scores = paired_calls(out, [], (data for data, _ in tests))
    assert len(scores) == len(tests)
    for value, (_, expected) in zip(scores, tests):
        if expected is not None:
            assert tuple(map(int,value.split())) == expected, (value,expected)
    headers = [(bytes(7)+bytes([tag,i<<4,((i+3)%16)<<4])+b"payload")[:n]
               for tag in (0,0xba,0xbb) for i in range(16) for n in (0,1,7,8,9,10,11,17)]
    header_count = 0
    for fault in (0,1,2):
        for quantum in (1,3,33):
            rows = paired_calls(out, [str(fault),str(quantum)], headers)
            assert len(rows) == len(headers)
            for data, line in zip(headers, rows):
                first = list(map(int,line.split(b"/")[0].split()))
                assert (first[0]<0 and first[1]==0) if fault==1 else (first[0]==0 and first[1]==1)
                if fault==2:
                    assert first[3]==0
                if fault==0 and len(data)>=10 and data[7] in (0xba,0xbb):
                    exponent=data[8 if data[7]==0xba else 9] >> 4
                    if exponent!=15:
                        expected=(44100 if exponent & 8 else 48000) << (exponent & 7)
                        assert first[-3:]==[64,1,expected], (data,first)
            header_count += len(rows)*2
    files = {"mlp": "luckynight-partial.mlp","truehd": "truehd_5.1.raw"}
    packet_count = 0
    for fmt, filename in files.items():
        path = samples/"lossless-audio"/filename
        for pipe in (False,True):
            for mode,quantum,error in (("chunks",4096,-1),("chunks",17,-1),("chunks",17,301),("ordinary",97,-1)):
                observations=[]
                for tag in ("stock","surface"):
                    payload=out/(tag+"-packets")
                    cmd=[out/(tag+"-input"),fmt,"pipe:0" if pipe else path,"257","-",mode,str(quantum),str(error),payload,"packets"]
                    p=subprocess.run(cmd,input=path.read_bytes() if pipe else None,capture_output=True,check=True)
                    observations.append((p.stdout,payload.read_bytes()))
                assert observations[0]==observations[1] and observations[0][1],(fmt,pipe,mode,error)
                if mode=="chunks" and error<0: assert observations[1][1]==path.read_bytes()
                packet_count+=1
    totals={"registered_probe_scores":len(tests)*2,"registered_headers":header_count,"file_and_pipe_reads":packet_count}
    (out/"results.json").write_text(json.dumps(totals,indent=2)+"\n")
    print(totals)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock",type=Path,required=True)
    cli.add_argument("--samples",type=Path,required=True)
    cli.add_argument("--out",type=Path,required=True)
    cli.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    args=cli.parse_args()
    out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
    binaries(args.stock.resolve(),out,args.native.resolve())
    check(args.samples.resolve(),out)
