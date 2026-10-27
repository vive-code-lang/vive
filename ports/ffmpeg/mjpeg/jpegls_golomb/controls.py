"""Change the checked Golomb decisions and exercise the original FFmpeg codec."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.jpegls_golomb.build import GROUPS
from mjpeg.jpegls_state.controls import compare
from mjpeg.jpegls_state.media import decode, reference, run
from mjpeg.registered_control import changed_binary


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("product", "source", "core", "charls", "reference", "work"):
        p.add_argument("--"+key, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--local", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    photo = (a.charls/"test/conformance/test8.ppm").read_bytes().split(b"\n", 3)[3]
    files = [a.charls/"test/conformance"/n for n in ("t8c1e0.jls", "t8c1e3.jls", "t16e0.jls")]
    base = a.product/"ffmpeg"
    rows = {}
    for label, old, new in (("order", "round: add k k 1", "round: add k k 2"),
                            ("flip", "  set flip 1", "  set flip 0")):
        binaries = {}
        for unit in (("jpeglsdec", "jpeglsenc") if a.local else ("jpeglsdec",)):
            binaries[unit] = changed_binary(a.product.resolve(), a.source.resolve(), a.core.resolve(),
                (a.work/label/unit).resolve(), GROUPS, ("golomb.vive", old, new),
                unit, a.cc, a.local, a.sanitize)
        pictures = {}
        for file in files:
            info, _, pixels = reference(a.reference, file)
            pair = [decode(exe, file, info["fmt"]) for exe in (base, binaries["jpeglsdec"])]
            assert pair[0][:2] == (0, pixels)
            assert pair[1][0]>=0 and b"Sanitizer" not in pair[1][2] and b"runtime error:" not in pair[1][2]
            delta = compare(pair[0][1], pair[1][1])
            pictures[file.name] = dict(status=pair[1][0], pixels=delta)
        assert pictures["t8c1e0.jls"]["pixels"]["changed"]
        for name in ("t8c1e3.jls", "t16e0.jls"):
            assert bool(pictures[name]["pixels"]["changed"]) == (label=="order")
        encodings = {}
        for near in (0, 2):
            args = ["-f","rawvideo","-pixel_format","rgb24","-video_size","256x256","-i","pipe:0",
                    "-frames:v","1","-c:v","jpegls","-pred",str(near),"-threads","1","-f","image2pipe","pipe:1"]
            pair = [run(exe,args,photo) for exe in (base,binaries.get("jpeglsenc",binaries["jpeglsdec"]))]
            assert pair[0][0]==pair[1][0]==0
            delta=compare(pair[0][1],pair[1][1])
            assert bool(delta["changed"])==(label=="order" or near==0)
            encodings[str(near)] = delta
        rows[label] = dict(edit=[old,new],decoder=pictures,encoder=encodings)
    (a.work/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
    print(json.dumps(rows),flush=True)

