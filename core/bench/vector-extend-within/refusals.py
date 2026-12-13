"""Compile concrete attempts to steal a source borrow or fabricate an initialized range."""
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
imports = ("import std.vector_extend_within (VectorExtendWithin, vector_extend_within_put, vector_extend_within_source)\n"
           "import std.owned_vector (Vector)\n")
cases={
"other_edit":("must derive from 'b'", """pub proc bad(a:ref<VectorExtendWithin<owner>>, b:ref<VectorExtendWithin<owner>>, item?:ref<owner>@b) ok a b item err a b
  call vector_extend_within_source<owner> a item ?
  return ok
end"""),
"live_source":("live read span or reference", """pub proc bad(edit:VectorExtendWithin<owner>, clone:owner) ok edit err edit clone
  locals view:ref<VectorExtendWithin<owner>> src:ref<owner>
  ref.local view edit
  call vector_extend_within_source<owner> view src else no_source
  call vector_extend_within_put<owner> edit clone else refused
  drop src
  drop view
  return ok
refused:
  drop src
no_source:
  drop view
  return err
end"""),
"forge":("private to its module", """pub proc bad(vec:Vector<owner>, first:word, stop:word, edit?:VectorExtendWithin<owner>) ok edit err vec first stop
  pack edit vec first stop
  return ok
end""")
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
