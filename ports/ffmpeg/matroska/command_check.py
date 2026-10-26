"""Grade the actual Vive Matroska elementary copy routes against pinned FFmpeg."""
import argparse
import json
import os
import select
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from remux.check import dump_bytes, good, probe, same
from matroska.check import block, cluster, document, element, tracks


def args(app, source, dest, mode, overwrite=True):
    audio = mode == "pcm"
    options = [] if mode in ("pcm","raw") else ["-bsf:v",mode]
    return [app,"-v","error",*(["-y"] if overwrite else []),"-f","matroska","-i",source,
            "-map","0:a:0" if audio else "0:v:0","-c:a" if audio else "-c:v","copy",
            *options,"-f","s16le" if audio else "m4v",dest]


def test_media(app, stock, source, out, modes, decode=False):
    data = source.read_bytes()
    rows = {}
    for mode in modes:
        ref = good(args(stock,source,"-",mode)).stdout
        offered = good(args(app,source,"-",mode)).stdout
        same("named input -> stdout ("+mode+")",offered,ref)
        same("real stdin/stdout",good(args(app,"pipe:0","pipe:1",mode),data=data).stdout,ref)
        path = out / (source.stem+"-"+mode.replace("=","_")+".elementary")
        path.write_bytes(b"replace me")
        good(args(app,source,path,mode))
        same("named sink",path.read_bytes(),ref)
        rows[mode] = len(ref)
        if decode and mode == "dump_extra":
            raw_args = ["-map","0:v:0","-fps_mode","passthrough","-pix_fmt","yuv420p",
                        "-c:v","rawvideo","-threads:v","1","-f","rawvideo","-"]
            full = good([stock,"-v","error","-i",source,*raw_args]).stdout
            yuv = good([stock,"-v","error","-f","m4v","-i","-",*raw_args],data=offered).stdout
            same("elementary decode against container display order",yuv,full)
            rows["decoded_yuv_bytes"] = len(yuv)
    return rows


def marked(work, src, ffprobe):
    obs = probe(ffprobe,src,nofill=True)
    meta = next(s for s in obs["streams"] if s["codec_type"]=="video")
    extra = dump_bytes(meta["extradata"])
    video = [p for p in obs["packets"] if p["stream_index"]==meta["index"]]
    intra = next(p["data"] for p in video if "K" in p["flags"])
    predicted = next(p["data"] for p in video if "K" not in p["flags"])
    tr = tracks(extra=element(0x63a2,extra))
    # A predicted picture falsely marked key precedes a true intra picture
    # explicitly marked non-key; one later intra already carries CodecPrivate.
    bodies = [(predicted,0x80),(intra,0),(extra+intra,0x80),(predicted,0)]
    vs = b"".join(element(0xa3,block(129,i*42,flags,payload)) for i,(payload,flags) in enumerate(bodies))
    path = work/"marked-and-prefixed.mkv"
    path.write_bytes(document(tr,cluster(vs+element(0xa3,block(257,0,0x80,b"\\x00\\x01"*12)),time=0),scale=1000000))
    return path


def check_refusal(argv, result, diagnostic):
    assert result.returncode == 1 and not result.stdout, (argv, result)
    assert diagnostic in result.stderr, (argv, result)
    assert b"Sanitizer" not in result.stderr and b"runtime error:" not in result.stderr, (argv, result)


def expect_refusal(argv, diagnostic, *, data=None):
    result = subprocess.run(argv, input=data, capture_output=True, timeout=15)
    check_refusal(argv, result, diagnostic)


def run(app, stock, sources, work):
    work.mkdir(parents=True,exist_ok=True)
    modes = ["pcm","raw","dump_extra","dump_extra=freq=all"]
    rows = {p.stem:test_media(app,stock,p,work,modes,decode=True) for p in sources}
    base = sources[0]
    authored = marked(work,base,stock.with_name("ffprobe"))
    rows[authored.stem] = test_media(app,stock,authored,work,modes)
    for kind in ("v","a"):
        single = work/("only-"+kind+".mkv")
        good([stock,"-v","error","-y","-i",base,"-map","0:"+kind+":0","-c","copy","-f","matroska",single])
        selected_modes = ["pcm"] if kind=="a" else modes[1:]
        rows[single.stem] = test_media(app,stock,single,work,selected_modes,decode=kind=="v")
        expect_refusal(args(app,single,"-","raw" if kind=="a" else "pcm"), b"Matroska output refused\n")
    data = base.read_bytes()
    # Even a known-size Segment on stdin remains a complete-buffer operation.
    with subprocess.Popen(args(app,"-","-","pcm"),stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        proc.stdin.write(data)
        proc.stdin.flush()
        assert proc.poll() is None and not select.select([proc.stdout],[],[],0.05)[0]
        proc.stdin.close()
        got = proc.stdout.read()
        assert proc.wait(timeout=10)==0 and not proc.stderr.read()
        same("processing after the producer closes",got,good(args(stock,base,"-","pcm")).stdout)
    rd,wr = os.pipe()
    os.close(rd)
    try:
        broken = subprocess.run(args(app,base,"-","pcm"),stdout=wr,stderr=subprocess.PIPE,timeout=10)
    finally:
        os.close(wr)
    assert broken.returncode != 0
    # An unchanged known Segment size rejects a physical truncation.
    sentinel = b"existing named output\\x00\\xff"
    corrupt = work/"corrupt.mkv"
    corrupt.write_bytes(data[:-1])
    protected = work/"preserved.out"
    absent = work/"never-created.out"
    protected.write_bytes(sentinel)
    expect_refusal(args(app,corrupt,protected,"pcm"), b"Matroska header refused\n")
    expect_refusal(args(app,"-",absent,"dump_extra"), b"Matroska header refused\n", data=corrupt.read_bytes())
    assert not absent.exists() and protected.read_bytes() == sentinel
    # A valid header and one accepted cluster precede a malformed final block.
    late = work/"late-corruption.mkv"
    simple = element(0xa3,block(257,0,0x80,b"abcd"))
    late.write_bytes(document(tracks(),cluster(simple)+cluster(b"\\xa3\\x89xx")))
    expect_refusal(args(app,late,protected,"pcm"), b"Matroska packet refused\n")
    expect_refusal(args(app,late,"-","pcm"), b"Matroska packet refused\n")
    expect_refusal(args(app,base,protected,"pcm",overwrite=False), os.fsencode(protected)+b": ")
    assert protected.read_bytes() == sentinel
    original = work/"same-source.mkv"
    original.write_bytes(data)
    alias = work/"same-inode.out"
    if not alias.exists(): os.link(original,alias)
    expect_refusal(args(app,original,original,"pcm"), os.fsencode(original)+b": ")
    expect_refusal(args(app,original,alias,"dump_extra"), os.fsencode(alias)+b": ")
    same("input survived same-file and hardlink destinations",original.read_bytes(),data)
    return {"outputs":rows,"refusals":["requested absent audio/video track","existing name without -y",
            "early and late corruption before named or streamed publication","same path and hard link preserved",
            "held input sees no bytes until EOF","closed output pipe fails"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("app","stock-build","work","report"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("sources",type=Path,nargs="+")
    a = p.parse_args()
    result = run(a.app,a.stock_build/"ffmpeg",a.sources,a.work)
    a.report.write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(result['outputs'])} elementary-copy media cases matched")
