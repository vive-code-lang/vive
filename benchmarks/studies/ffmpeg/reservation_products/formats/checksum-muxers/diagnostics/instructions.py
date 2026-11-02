"""Measure instructions inside the actual formatter ABI, excluding setup and its fixed preflight."""
import argparse
import json
from pathlib import Path
import subprocess

SYMBOL = "vive_bench_format_checksum_prefix"


def marked(driver, library, symbol, shape, calls, profile):
    command = ["valgrind","--quiet","--tool=callgrind","--collect-atstart=no","--toggle-collect="+symbol,
               "--callgrind-out-file="+str(profile),driver,shape,library,symbol,str(calls),"8116"]
    result = subprocess.run(command,check=True,stdout=subprocess.PIPE,text=True)
    instructions = int(next(line.split()[1] for line in profile.read_text().splitlines() if line.startswith("summary:")))
    return instructions,int(result.stdout.split()[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built",required=True,type=Path)
    parser.add_argument("--variant",nargs=2,action="append",default=[],metavar=("NAME","LIBRARY"))
    parser.add_argument("--work",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    args = parser.parse_args()
    kernel = args.built.resolve()/"native/format_checksum_prefix"
    args.work.mkdir(parents=True,exist_ok=True)
    arms = {name:(kernel/(name+".so"),symbol) for name,symbol in
            [("before",SYMBOL),("after",SYMBOL),("cpp","cpp_checksum_prefix"),("rust","rust_checksum_prefix")]}
    arms.update({name:(Path(library).resolve(),SYMBOL) for name,library in args.variant})
    rows = []
    for shape in ("video","audio","extrema"):
        digests = set()
        for name,(library,symbol) in arms.items():
            counts,outputs = zip(*(marked(kernel/"driver",library,symbol,shape,n,args.work/f"{shape}-{name}-{n}.callgrind")
                                   for n in (48,96)))
            if counts[1]<=counts[0]:
                raise RuntimeError(f"Callgrind did not mark {symbol} in {library}")
            digests.add(outputs)
            rows.append({"shape":shape,"arm":name,"Ir_48":counts[0],"Ir_96":counts[1],
                         "Ir_per_prefix":(counts[1]-counts[0])/48,"digests":list(outputs)})
        if len(digests)!=1:
            raise ValueError(f"formatter checksums differ for {shape}")
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps({"scope":"Formatter entry through return. Subtract 48 from 96 calls to remove fixed preflight.",
                                    "rows":rows},indent=2)+"\n")
    print(f"{len(rows)} marked native shape/arm combinations")


if __name__=="__main__":
    main()
