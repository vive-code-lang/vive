"""Change one coding-state rule at a time in the actual encoder and decoder."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.jpegls_state.build import GROUPS
from mjpeg.jpegls_state.media import decode, run
from mjpeg.registered_control import changed_binary

EDITS = {"seed": ("add n range 32", "add n range 160"),
         "near-threshold": ("a large factor 2 3 3 near", "a large factor 2 3 5 near")}


def compare(a, b):
    common = min(len(a), len(b))
    first = next((i for i,(x,y) in enumerate(zip(a,b)) if x != y), common)
    return dict(bytes=[len(a),len(b)], changed=sum(x != y for x,y in zip(a,b)) + abs(len(a)-len(b)),
                first=first if a != b else None)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("product","source","core","charls","work"):
        p.add_argument("--"+arg, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--local", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    base = a.product.resolve()/"ffmpeg"
    conformance = a.charls/"test/conformance"
    _, _, _, photo = (conformance/"test8.ppm").read_bytes().split(b"\n",3)
    result = {}
    for name in EDITS:
        changed = changed_binary(a.product.resolve(), a.source.resolve(), a.core.resolve(),
                                 (a.work/name).resolve(), GROUPS, ("state.vive", *EDITS[name]),
                                 "jpegls", a.cc, a.local, a.sanitize)
        rows = {}
        for filename in ("t8c1e0.jls","t8c1e3.jls"):
            outputs = [decode(binary, conformance/filename, "rgb24") for binary in (base,changed)]
            rows[filename] = dict(status=[x[0] for x in outputs], pixels=compare(outputs[0][1],outputs[1][1]))
        for near in (0,2):
            cmd = ["-f","rawvideo","-pixel_format","rgb24","-video_size","256x256","-i","pipe:0",
                   "-frames:v","1","-c:v","jpegls","-pred",str(near),"-threads","1","-f","image2pipe","pipe:1"]
            outputs = [run(binary,cmd,photo) for binary in (base,changed)]
            assert all(x[0] == 0 and x[1] for x in outputs)
            rows["encoder-near-"+str(near)] = compare(outputs[0][1],outputs[1][1])
        assert rows["t8c1e3.jls"]["pixels"]["changed"] and rows["encoder-near-2"]["changed"]
        assert bool(rows["t8c1e0.jls"]["pixels"]["changed"]) == (name == "seed")
        assert bool(rows["encoder-near-0"]["changed"]) == (name == "seed")
        result[name]=dict(edit=list(EDITS[name]), cases=rows)
    (a.work/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
