"""Compare registered AVR and PVF stream setup, AVIO and PCM against the pinned native demuxers."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from avr import fixtures as avr
from pvf import fixtures as pvf
from upstream.packages.pcm_headers import packages
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object


def clients(stock, work, native, providers=packages):
    objs, libs, probes = [], [], {}
    for provider in providers:
        rel = Path(provider.caller + ".c")
        name = provider.feature
        source = overlay(stock, work, provider)
        link = work / ("link-" + name)
        lib = provider.library(link, native, compile_recipe(stock, rel)[0], CORE / "runtime")
        flags = ["-DCONFIG_LIBVIVE_" + name.upper() + "=1", "-I" + str(link)]
        objs.append(registered_object(stock, rel, source, work / (name + ".o"), *flags))
        libs.append(lib)
        driver = work / (name + "-client.c")
        driver.write_text('#define INPUT_STREAM_FAULT\n#define INPUT_FORMAT "' + name +
                          '"\n#include "' + str(HERE / "input_client.c") + '"\n')
        probes[name] = []
        for arm, src, extra, archives in (("stock", stock / "src" / rel, [], []), ("surface", source, flags, [lib])):
            obj = registered_object(stock, rel, src, work / (arm + "-" + name + ".o"),
                                    "-Davformat_new_stream=pcm_test_new_stream", *extra)
            probes[name].append(link_client(stock, driver, work / (name + "-" + arm), [obj], archives))
    cli = []
    for name in ("ffmpeg", "ffprobe"):
        lines = subprocess.check_output(["make","-snW","libavformat/libavformat.a","V=1",name+"_g"],cwd=stock,text=True)
        cmd = shlex.split(next(line for line in lines.splitlines() if f" -o {name}_g " in line))
        i = cmd.index(name + "_g")
        dest = work / name
        cmd[i:i + 1] = [dest, *objs]
        subprocess.run([*cmd,*libs],cwd=stock,check=True)
        cli.append((stock/name, dest))
    return *cli, probes


def atari_recording(path):
    wire = path.read_bytes()
    assert wire.startswith(b"2BIT")
    raw_channels, depth, mask = struct.unpack_from(">3H", wire, 12)
    width = (depth + 7) // 8
    assert raw_channels in (0,65535) and depth == 8
    signed = bool(mask & 1)
    sample = (lambda x: x - 256 if x >= 128 else x) if signed else (lambda x: x-128)
    expected = b"".join(struct.pack("<h",sample(x)<<8) for x in wire[128:])
    return path, "pcm_s8" if signed else "pcm_u8", expected


def check(stock, work, native, recordings, speech):
    tools, inspect, apis = clients(stock, work, native)
    results = {}
    for fmt, fixtures in (("avr",avr),("pvf",pvf)):
        folder = work / (fmt + "-inputs")
        folder.mkdir()
        media = fixtures.inputs(folder)
        if fmt == "avr" and recordings:
            media.update({p.stem:atari_recording(p) for p in sorted(recordings.glob("*.AVR"))})
        if fmt == "pvf" and speech:
            for p in sorted(speech.glob("*.pvf")):
                ref = p.with_suffix(".s16le")
                media[p.stem] = p, None, ref.read_bytes() if ref.exists() else None

        groups = Counter()
        def compare(group, apps, args, wire=None, env=None):
            a, b = (subprocess.run([exe,*args],input=wire,capture_output=True,env=env) for exe in apps)
            assert a.returncode >= 0 and (a.returncode,a.stdout)==(b.returncode,b.stdout), (
                fmt,group,args,a.returncode,b.returncode,a.stdout[:110],b.stdout[:110],a.stderr[:150],b.stderr[:150])
            groups[group] += 1
            return a
        for n,(p,codec,expected) in media.items():
            options = ["-v","error"]
            for pipe in (False,True):
                source, wire = ("pipe:0",p.read_bytes()) if pipe else (p,None)
                result = compare("probe_and_packets",inspect,[*options,"-show_entries",
                                 "format=format_name:stream=codec_name,sample_rate,channels,duration_ts,bits_per_sample,time_base:"
                                 "packet=pts,dts,duration,pos,size,flags","-of","json",source],wire)
                if codec:
                    # Compressed geometry may be valid despite a physically truncated original.
                    assert result.returncode == 0 and json.loads(result.stdout)["streams"][0].get("codec_name") == codec,(fmt,n,pipe,result.stderr)
                for op, kind, encoding in (("packet_payload","copy","data"),("decoded","pcm_s16le","s16le")):
                    result = compare(op,tools,[*options,"-i",source,"-map","0:a:0","-c:a",kind,"-f",encoding,"pipe:1"],wire)
                    if expected is not None and op == "decoded":
                        assert result.returncode == 0 and result.stdout == expected,(fmt,n,pipe,len(result.stdout),len(expected))
                if n in ("native-16","native-16-2","reserved-fields","attached-signs","wrapped-i32","INTRO","M_PLAYER"):
                    for time in ("0.001","0.023","1.75"):
                        compare("seek",tools,[*options,"-ss",time,"-i",source,"-t","0.009","-f","s16le","pipe:1"],wire)

            api = apis[fmt]
            if n.startswith("cut-") or n in ("native-16","native-16-2","channel-1","channel-256","channel-257","probe-width-257","cr-at-magic","wrong-magic"):
                for prefix in (0,1,3,4,5,7,12,13,14,15,16):
                    result = compare("short_probe",api,["probe",p,str(prefix)])
                    assert result.returncode == 0
                    assert int(result.stdout.split()[1]) == fixtures.score(p.read_bytes()[:prefix]),(fmt,n,prefix,result.stdout)
            if n in ("native-16","native-16-2","native-64","native-64-128","attached-signs","long-truncated",
                     "channel-1","cut-14","cut-25","rate-zero","wrong-magic"):
                for quantum in (1,7,257):
                    for allow_seek in (0,1):
                        for stamp in (-1,17,1031):
                            force = int(n == "wrong-magic")
                            args = ["io",p,str(quantum),str(allow_seek),str(force),str(stamp)]
                            assert compare("custom_avio",api,args).returncode == 0
            if n in ("native-16","native-16-2","channel-1","cut-25","rate-zero","channels-0","bad-first"):
                result = compare("stream_allocation",api,["io",p,"31","1","1","-1"],
                                 env={**os.environ,"VIVE_FAIL_NEW_STREAM":"1"})
                if fmt == "avr" or codec:
                    assert result.stdout.startswith(b"open -12\n"),(fmt,n,result.stdout[:250])
        results[fmt] = dict(groups)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("--native",type=Path,default=CORE/".lake/build/bin/nativeC")
    parser.add_argument("--atari",type=Path,help="original 2BIT .AVR recordings")
    parser.add_argument("--pvf",type=Path,help="vgetty PVF fixtures with corresponding .s16le references")
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        totals=check(args.stock.resolve(),Path(tmp),args.native.resolve(),args.atari,args.pvf)
        print(json.dumps(totals))
        if args.report:
            args.report.write_text(json.dumps(totals,indent=2)+"\n")
