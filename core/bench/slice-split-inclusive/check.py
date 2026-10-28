"""Use the shared custody auditor on Rust's double-ended inclusive split."""
import importlib.util
import os
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
shared = here.parent / "slice-split"
spec = importlib.util.spec_from_file_location("split_receiver", shared / "check.py")
suite = importlib.util.module_from_spec(spec)
spec.loader.exec_module(suite)

def corpus():
    controls, trials = suite.cases_and_denials()
    def inclusive(c):
        n,first,size,_,limit,walk,pred,stop = c
        return n,first,size,4,limit,walk,pred,stop
    return ([inclusive(c) for c in controls if c[3] == 0],
            [(inclusive(c),d) for c,d in trials if c[3] == 0])

with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    common = (shared/"trace.vive.in").read_text().split("private proc scan_one",1)[0]
    library = os.path.relpath(here.parents[1]/"std/slice_split_inclusive.vive",work)
    source = work/"probe.vive"
    source.write_text((here/"trace.vive.in").read_text().replace("@COMMON@",common.replace("@STD@",library)))
    suite.check(work, True, source, here/"stock.rs", corpus)
