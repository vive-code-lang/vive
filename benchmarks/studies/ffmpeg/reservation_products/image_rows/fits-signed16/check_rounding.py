"""Compare every signed-16 pixel and its floating-point flags against strict scalar C."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args=parser.parse_args()
    products=args.cache/"historical/reservation-products/fits-signed16"
    fixture=json.loads((Path(__file__).with_name("study.json")).read_text())["sample"]
    data=Path(json.loads((products/"inputs.json").read_text())["x0cj"]).read_bytes()
    rows=[]
    with tempfile.TemporaryDirectory() as temp:
        scratch=Path(temp)
        pixels=scratch/"pixels"
        offset=fixture["offset"]
        pixels.write_bytes(data[offset:offset+2*fixture["pixels"]])
        for byte_order, arms in (("little",("scalar","r56","fixed","quad","candidate")),
                                 ("big",("scalar","r56","candidate"))):
            env=os.environ.copy()
            env.pop("FITS_BIG",None)
            if byte_order=="big":
                env["FITS_BIG"]="1"
            for rounding in ("nearest","up","down","zero"):
                reference=None
                for arm in arms:
                    dst=scratch/arm
                    mode="scalar" if arm=="scalar" else "vive"
                    output=subprocess.check_output([products/"row"/arm,pixels,mode,"1","512",rounding,dst],env=env)
                    report=json.loads(output)
                    observed=(dst.read_bytes(),report["flags"],report["low"],report["factor"])
                    if arm=="scalar":
                        reference=observed
                    elif observed!=reference:
                        raise ValueError((arm,rounding,byte_order,"pixels or floating-point state differ"))
                    rows.append({"arm":arm,"rounding":rounding,"order":byte_order,
                                 "bytes":len(observed[0]),"flags":report["flags"]})
    args.out.write_text(json.dumps(rows,indent=2)+"\n")
    print(f"{len(rows)} complete row, rounding and endian checks")


if __name__=="__main__":
    main()
