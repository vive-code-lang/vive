"""Keep a removed mandatory item alive across early close and reuse of its heap."""
import json
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/".lake/build/bin"
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    source = HERE / "held.vive"
    sp.run([BIN/"vive","check",source],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,"held_trace","vive_shift"]))
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
            "-I",CORE/"runtime","-I",tmp,HERE.parent/"vector-shifts/audit.c","-o",tmp/"held"],check=True)
    trials = [(*v,0,0,deny) for v in product((0,1,2**64-1),repeat=2) for deny in (-1,0,1,2,3)]
    texts = sp.check_output([tmp/"held"],text=True,input="".join(" ".join(map(str,t))+"\n" for t in trials))
    for (a,b,_,_,deny),line in zip(trials,texts.splitlines(),strict=True):
        valid = not 0<=deny<3
        value = ((7*33 + b)*33 + a) % 2**64
        releases = [(2,b),(1,a)] if valid else [(1,a)] if deny==2 else []
        assert line.split()==[str(int(valid)),str(value if valid else 0),str(3 if valid else deny+1),
                              *(f"{i},16,{v}" for i,v in releases)]
        opts = ["--deny-allocation",str(deny)] if deny>=0 else []
        ref = json.loads(sp.check_output([BIN/"nativeC","reference",source,"held_trace",str(a),str(b),"0","0",
                                          *opts,"--fuel","3000000"]))
        assert ref==dict(status="ok" if valid else "err",result=value if valid else None)
    print(len(trials),"mandatory histories and Reference; removed obligation outlives closed heap")
