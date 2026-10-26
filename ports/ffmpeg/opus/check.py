"""Compare checked Opus TOCs with the registered FFmpeg decoder parser."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from upstream.avclient import client_link


def check(native,runtime,stock,work,sanitize=False):
    work.mkdir(parents=True,exist_ok=True)
    generated=[]
    for name in ("opus_head","opus_packet","opus_toc"):
        path=work/(name+".c")
        with path.open("wb") as out:
            subprocess.run([native,"export",HERE/"packet.vive",name,"vive_"+name],stdout=out,check=True)
        generated.append(str(path.resolve()))
    link=client_link(stock.resolve()); link[0]=os.environ.get("CC","cc")
    i=link.index("ffprobe_g"); exe=(work/"opus-grammar").resolve()
    flags=["-fsanitize=address,undefined","-fno-sanitize-recover=all"] if sanitize else []
    link[i:i+1]=[str(exe),"-std=c11","-O2",*flags,"-I",str(runtime.resolve()),"-I",str(stock.resolve()),
                 "-I",str((stock/"src").resolve()),str(HERE/"check.c"),*generated]
    subprocess.run(link,cwd=stock,check=True)
    cases=[]
    def case(name,kind,p,expected,*,stock_value=None,declared=None):
        cases.append((name,kind,p,len(p) if declared is None else declared,expected,stock_value))
    d=[480,960,1920,2880]*3+[480,960]*2+[120,240,480,960]*4
    for i,samples in enumerate(d):
        for stereo in (0,4):
            toc=i*8+stereo
            for code,tail,frames in ((0,b"",1),(1,b"ab",2),(2,b"\1ab",2),
                                     (3,b"\x82\1ab",2),(3,b"\x42\2abzz",2)):
                coded=samples*frames
                case(f"config-{i}-{stereo}-{code}-{tail.hex()}",b"P",bytes([toc+code])+tail,[coded],stock_value=coded)
    for name,p,samples in (("48-frames",b"\x83\x30",5760),("60ms-two-frames",b"\x19",5760),
             ("vbr-long-length",b"\x82\xfc\xff"+bytes(1272),240),
             ("continued-padding",b"\x83\x41\xff\x01"+bytes(255),120),
             ("implicit-limit",b"\x80"+bytes(1275),120)):
        case(name,b"P",p,[samples],stock_value=samples)
    invalid={"empty":b"","too-many-frames":b"\x83\x31","zero-count":b"\x83\0",
             "odd-cbr":b"\x81a","missing-count":b"\x83","short-vbr-len":b"\x82\xfc",
             "vbr-length-exceeds":b"\x82\x05aa",
             "unterminated-padding":b"\x83\x41\xff","over-120ms":b"\x1b\x03",
             "single-oversize":b"\x80"+bytes(1276),"multi-cbr-residue":b"\x83\x03ab"}
    for name,p in invalid.items(): case(name,b"P",p,None,stock_value=0)
    # FFmpeg 8.1.1's registered parser accepts these two malformed code-3
    # shapes. Keep both observed differences visible in the differential.
    case("excess-cbr-padding",b"P",b"\x83\x41\5z",None,stock_value=120)
    case("last-variable-oversize",b"P",b"\x83\x81"+bytes(1276),None,stock_value=120)
    case("span-overrun",b"P",b"\x80",None,declared=2)
    for name,p,n in (("cbr-padding",b"\x83\x41\5z",120),("last-vbr",b"\x83\x81"+bytes(1276),120),
                     ("zero-count",b"\x83\0",0),("long-count",b"\x1b\x3f",181440),
                     ("two-frames-no-size",b"\x82",240),("empty",b"",None),("missing-count",b"\x83",None)):
        case("container-toc-"+name,b"T",p,None if n is None else [n])
    for ch in (1,2):
        for skip,rate,gain in ((0,0,0),(120,48000,-256),(65535,4294967295,32767),(312,8000,-32768)):
            head=b"OpusHead"+struct.pack("<BBHIhB",1,ch,skip,rate,gain,0)
            case(f"header-{ch}-{skip}",b"H",head,[ch,skip,rate,gain&((1<<64)-1)])
    header=b"OpusHead"+struct.pack("<BBHIhB",1,2,312,44100,0,0)
    for name,p in {"bad-tag":b"X"+header[1:],"unsupported-version":header[:8]+b"\2"+header[9:],
                   "missing-channel":header[:9]+b"\0"+header[10:],"family-zero-three-channels":header[:9]+b"\3"+header[10:],
                   "mapped-family":header[:-1]+b"\1", "short-header":header[:-1],"extra-header":header+b"x"}.items():
        case(name,b"H",p,None)
    case("short-header-span",b"H",header,None,declared=32)
    binary=b"".join(kind+struct.pack("<II",len(p),n)+p for _,kind,p,n,_,_ in cases)
    request=work/"grammar.bin"; request.write_bytes(binary)
    with request.open("rb") as inp:
        proc=subprocess.run([exe],stdin=inp,capture_output=True,check=True)
    lines=proc.stdout.splitlines(); assert len(lines)==len(cases) and not proc.stderr
    for line,(name,_,__,___,answer,stock_value) in zip(lines,cases):
        got,ff,*actual=map(int,line.split())
        assert got==(answer is not None) and (not got or actual==answer),(name,line,answer)
        if stock_value is not None: assert ff==stock_value,(name,line,stock_value)
    return {"total":len(cases),"accepted":sum(c[4] is not None for c in cases),
            "refused_with_scalar_sentinels":sum(c[4] is None for c in cases),
            "matched_registered_packet_durations":sum(c[4] is not None and c[5] is not None for c in cases),
            "preserved_ffmpeg_differences":["Code-3 CBR claims five trailing padding bytes with only one supplied.",
                 "Code-3 VBR ends in a 1,276-byte implied frame. Checked refuses both. The registered FFmpeg 8.1.1 parser returns 120 samples for both."]}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("native-c","runtime","stock-build","work","report"): parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--sanitize",action="store_true"); a=parser.parse_args()
    result=check(a.native_c,a.runtime,a.stock_build,a.work,a.sanitize)
    a.report.write_text(json.dumps(result,indent=2)+"\n"); print(result)
