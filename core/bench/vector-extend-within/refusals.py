"""Compile concrete attempts to steal a source borrow or fabricate an initialized range."""
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
imports = "import std.vector_extend_within (VectorExtendWithin, vector_extend_within_put, vector_extend_within_source)\n"
cases={
"other_edit":("must derive from 'b'", """pub fn bad a b:&VectorExtendWithin<owner> -> item:&owner@b
  return vector_extend_within_source(a)?"""),
"live_source":("live read span or reference", """pub fn bad edit cursor:VectorExtendWithin<owner> take clone:owner ! clone
  using view := &cursor
    using src := vector_extend_within_source(view)?
    vector_extend_within_put(edit cursor, move clone)?"""),
"forge":("private to its module", """pub fn bad take vec:buffer<owner> take first stop:word -> cursor:VectorExtendWithin<owner> ! vec first stop
  pack cursor vec first stop""")
}
records={}
for name,(expected,body) in cases.items():
    src=out/(name+".vive")
    src.write_text(imports+body+"\n")
    bins=issuer/".lake/build/bin"
    for mode,argv in (("check",[bins/"vive","check",src]),("export",[bins/"nativeC","export",src,"bad","vive_bad"])):
        p=subprocess.run(argv,capture_output=True,text=True)
        assert p.returncode==1 and expected in p.stderr,(name,mode,p.stderr)
        records[name+"/"+mode]=p.stderr.strip()
(out/"results.json").write_text(json.dumps(records,indent=2)+"\n")
print(records,flush=True)
