"""Change RGB regular and interruption decisions and decode the original reference images."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.jpegls_sample.build import GROUPS
from mjpeg.jpegls_state.controls import compare
from mjpeg.jpegls_state.media import decode, reference
from mjpeg.registered_control import changed_binary

PREDICTION = "../jpegls_decode/rows/prediction.vive"
EDITS = {"gradient": (PREDICTION, "value = q0 * 81", "value = q0 * 9"),
         "run-interruption": ("sample.vive", "error = if b < a", "error = if a < b")}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("product","source","core","charls","reference","work"):
        p.add_argument("--"+arg, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--local", action="store_true")
    p.add_argument("--sanitize", action="store_true")
    a = p.parse_args()
    films=[a.charls/"test/conformance"/n for n in ("t8c2e0.jls","t8c2e3.jls","t8c1e0.jls")]
    films.append(a.charls/"unittest/test8_ilv_sample_rm_7.jls")
    result={}
    for name,change in EDITS.items():
        mutant=changed_binary(a.product.resolve(),a.source.resolve(),a.core.resolve(),(a.work/name).resolve(),
                              GROUPS,change,"jpeglsdec",a.cc,a.local,a.sanitize,imports=(PREDICTION,))
        rows={}
        for film in films:
            info,error,oracle=reference(a.reference,film)
            assert info and not error
            base=decode(a.product/"ffmpeg",film,"rgb24")
            altered=decode(mutant,film,"rgb24")
            assert base[:2]==(0,oracle)
            delta=compare(oracle,altered[1])
            assert bool(delta["changed"])==(info["mode"]==2), (name,film,delta)
            rows[film.name]=dict(status=altered[0],pixels=delta)
        result[name]=dict(edit=change,originals=rows)
    (a.work/"results.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
