"""Keep a removed mandatory item alive across early close and reuse of its heap."""
from itertools import product
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BIN = CORE/".lake/build/bin"

sys.path.insert(0, str(CORE.parent))
from core.bench.held_owners import held_pair
from core.tests.integration.reference_cases import check_owner_calls

with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    source = HERE / "held.vive"
    sp.run([BIN/"vive","check",source],check=True)
    (tmp/"unit.c").write_bytes(sp.check_output([BIN/"nativeC","export",source,"held_trace","vive_shift"]))
    sp.run([os.getenv("CC","cc"),"-O2","-std=c11","-fsanitize=address,undefined","-fno-sanitize-recover=all",
            "-I",CORE/"runtime","-I",tmp,HERE.parent/"vector-shifts/audit.c","-o",tmp/"held"],check=True)
    trials = [(*v,0,0,deny) for v in product((0,1,2**64-1),repeat=2) for deny in (-1,0,1,2,3)]
    check_owner_calls(CORE, source, "held_trace", tmp/"held", trials, held_pair, fuel=3_000_000)
    print(len(trials),"mandatory histories and Reference; removed obligation outlives closed heap")
