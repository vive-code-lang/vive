"""Reject a crossed root, a forged position, and reversing a bounded cursor."""
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp)
    lib=os.path.relpath(CORE/"std/slice_split_predicate.vive",root)
    tests={
        "bounded_back":("expected SliceSplit<word,SplitBothEnds>", """
proc bad in data:slice<word> it:SliceSplit<word,SplitAtMost>@data ok = err =
  locals scan:SplitScan<word,SplitBothEnds>@data
  call slice_split_next_back<word> data it scan -> issue issue
issue:
  fault
end"""),
        "crossed_probe":("different view", """
proc bad in a:slice<word> b:slice<word> probe:SplitProbe<word,SplitBothEnds>@a yes:word ok = err =
  locals scan:SplitScan<word,SplitBothEnds>@b
  call slice_split_answer<word,SplitBothEnds> b probe yes scan -> issue issue
issue:
  fault
end"""),
        "forge_probe":("private to its module", """
proc bad in data:slice<word> bounds:SplitBounds i:word b:word probe?:SplitProbe<word,SplitBothEnds>@data ok data probe err =
  pack probe bounds i b
  return ok
end"""),
        "live_chunk":("live read span or reference", """
proc bad in vec:buffer<word> n:word ok = err =
  locals data:slice<word> it:SliceSplit<word,SplitBothEnds>@data scan:SplitScan<word,SplitBothEnds>@data part:slice<word>
  slice.open data vec 0 n else no_view
  call slice_split<word> data it else no_iter
  call slice_split_next<word,SplitBothEnds> data it scan else no_scan
  call slice_split_finish<word,SplitBothEnds> data scan it part else no_part
  drop it
  drop data
  fault
no_view:
  fault
no_iter:
  fault
no_scan:
  fault
no_part:
  fault
end""")
    }
    for label,(message,body) in tests.items():
        src=root/(label+".vive");src.write_text("import "+lib+"\n"+body+"\n")
        r=sp.run([CORE/".lake/build/bin/vive","check",src],capture_output=True,text=True)
        assert r.returncode==1 and message in r.stderr,(label,r.returncode,r.stderr)
        print(label,r.stderr.strip())
