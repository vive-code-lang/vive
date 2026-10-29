"""A seed cannot be abandoned, settled into the other collection, or moved through a live loan."""
from pathlib import Path
import json
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
lib=here.parents[1]/"std/sequence_resize.vive"
cases={
    "abandon":(["no implicit disposer"],"""proc bad in edit:ResizeClone<Vector<owner>,owner> ok - err -
  drop edit
  return ok
end"""),
    "different_collection":(["expected ResizeClone"],"""proc bad in edit:ResizeClone<Deque<owner>,owner> vec?:Vector<owner> ok vec err edit
  call vector_resize_last<owner> edit vec ?
  return ok
end"""),
    "live_seed":(["has a live read span or reference"],"""proc bad in edit:ResizeClone<Vector<owner>,owner> vec?:Vector<owner> ok vec err edit
  locals view:ref<ResizeClone<Vector<owner>,owner>> seed:ref<owner>
  ref.local view edit
  call resize_clone_seed<Vector<owner>,owner> view seed else unview
  call vector_resize_last<owner> edit vec else still_open
  drop seed
  drop view
  return ok
still_open:
  drop seed
unview:
  drop view
  return err
end""")
}
results={}
for name,(reasons,body) in cases.items():
    src=out/(name+".vive");src.write_text("import "+os.path.relpath(lib,out)+"\n"+body+"\n")
    bins=issuer/".lake/build/bin"
    for tool,args in [("check",[bins/"vive","check",src]),("export",[bins/"nativeC","export",src,"bad","vive_bad"])]:
        p=subprocess.run(args,capture_output=True,text=True)
        assert p.returncode==1 and any(r.lower() in p.stderr.lower() for r in reasons),(name,tool,p.stderr)
        results[name+"/"+tool]=p.stderr.strip()
(out/"results.json").write_text(json.dumps(results,indent=2)+"\n");print(results)
