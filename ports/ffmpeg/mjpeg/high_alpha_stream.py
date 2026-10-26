"""Compare fresh JPEG frames with a single pinned MJPEG decoder reusing its buffers."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))

from alpha_check import FULL_K, SMALL_K
from check import ROOT, Stock, UPSTREAM
from jpeg_fixtures import make
from progressive_fixtures import make_progressive


SEQUENCES = {
    "full-then-small": ["fullA", "fullB"]*4 + ["smallA"]*5,
    "small-only": ["smallA", "smallB", "smallPg"]*4,
    "alternate": ["fullPg", "smallA", "fullA", "smallPg", "fullB", "smallB"]*3,
    "small-full-small": ["smallA"]*4 + ["fullA"]*5 + ["smallA"]*5,
}


def make_packet(width, height, name, seed):
    factors = SMALL_K if name.startswith("small") else FULL_K
    if name.endswith("Pg"):
        return make_progressive(width,height,factors,precision=12,restart=2,seed=seed)[0]
    return make(width,height,factors,precision=12,sof=193,restart=2,seed=seed)[0]


def compare(stock, cli, width, height):
    names = ("smallA","smallB","fullA","fullB","smallPg","fullPg")
    packets = {n:make_packet(width,height,n,s) for n,s in zip(names,(0,5,0,4,7,9))}
    fresh = {}
    for name, packet in packets.items():
        ref = stock.decode(packet,"yuva420p16le")
        run = subprocess.run([cli,"-f","image2pipe","-i","pipe:0","-pix_fmt","yuva420p16le",
                             "-f","rawvideo","pipe:1"],input=packet,capture_output=True,timeout=30)
        assert ref.returncode==run.returncode==0 and ref.stdout==run.stdout
        fresh[name] = ref.stdout
    cw, ch = (width+1)//2, (height+1)//2
    pw, ph = (cw+7)//8*8, (ch+7)//8*8
    stride = 2*width
    start = 2*(width*height+2*cw*ch)
    size = start + stride*height
    records = {}
    for label, sequence in SEQUENCES.items():
        run = subprocess.run([stock.ffmpeg,"-v","error","-xerror","-threads","1","-f","mjpeg",
            "-i","pipe:0","-fps_mode","passthrough","-pix_fmt","yuva420p16le","-f","rawvideo","pipe:1"],
            input=b"".join(packets[n] for n in sequence),capture_output=True,timeout=30)
        assert not run.returncode and len(run.stdout)==size*len(sequence),run.stderr
        frames = []
        for i, name in enumerate(sequence):
            actual = run.stdout[i*size:(i+1)*size]
            previous = [fresh[n] for n in sequence[:i] if n.startswith("full")]
            changes = [j for j,(a,b) in enumerate(zip(actual,fresh[name])) if a!=b]
            for j in changes:
                y, column = divmod(j-start,stride)
                # These bytes are neither from an explicitly widened row nor
                # from a written part of the cropped final coded 8x8 block.
                assert name.startswith("small") and y>=ch and column>=width
                assert y>=ph or column>=2*pw
            item = {"index":i,"input":name,"different_bytes":len(changes)}
            if changes:
                j = changes[0]
                item["first"] = {"frame_byte":j,"alpha_row":(j-start)//stride,
                    "alpha_row_byte":(j-start)%stride,"stream":actual[j],"fresh":fresh[name][j]}
                item["bytes_equal_to_a_preceding_full_alpha_frame"] = sum(
                    any(before[j]==actual[j] for before in previous) for j in changes)
            frames.append(item)
        # The small-only control never populated the otherwise uninitialized area.
        if label=="small-only":
            assert all(f["different_bytes"]==0 for f in frames)
        records[label] = frames
    return {"geometry":[width,height], "stock_fresh_images_equal_to_checked":len(fresh),
            "raw_frame_bytes":size, "sequences":records}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build",type=Path,required=True)
    parser.add_argument("--cli",type=Path,required=True)
    parser.add_argument("--report",type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        stock=Stock(args.stock_build.resolve(),Path(t))
        results=[]
        for w,h in ((19,23),(37,31),(63,49)):
            for run in (1,2):
                observed=compare(stock,args.cli.resolve(),w,h)
                observed["run"]=run
                results.append(observed)
        report={"stock_source":UPSTREAM,"stock_banner":stock.version,
            "stock_build":os.path.relpath(args.stock_build.resolve(),ROOT),
            "single_image_cli":os.path.relpath(args.cli.resolve(),ROOT),
            "stream_decoder_threads":1, "results":results}
        args.report.write_text(json.dumps(report,indent=2)+"\n")


if __name__=="__main__":
    main()
