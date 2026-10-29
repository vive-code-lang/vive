"""Both phases of comparator search belong to the exact deque that produced them."""
from pathlib import Path
import json
import os
import subprocess
import sys

here=Path(__file__).resolve().parent
issuer,out=map(Path,sys.argv[1:])
out.mkdir()
library=here.parents[1]/"std/deque_search.vive"
cases={
    "probe":"""proc bad in left:ref<Deque<word>> right:ref<Deque<word>> scan:DequeSearch<word>@left pending?:DequeSearchProbe<word>@right item?:ref<word>@right ok left right pending item err left right scan
  call deque_search_probe<word> right scan pending item ?
  return ok
end""",
    "answer":"""proc bad in left:ref<Deque<word>> right:ref<Deque<word>> pending:DequeSearchProbe<word>@left order:word scan?:DequeSearch<word>@right ok left right order scan err left right pending order
  call deque_search_answer<word> right pending order scan ?
  return ok
end"""
}
results={}
for name,body in cases.items():
    src=out/(name+".vive")
    src.write_text("import "+os.path.relpath(library,out)+"\n"+body+"\n")
    bins=issuer/".lake/build/bin"
    for tool,args in [("check",[bins/"vive","check",src]),("export",[bins/"nativeC","export",src,"bad","vive_bad"])]:
        p=subprocess.run(args,text=True,capture_output=True)
        assert p.returncode==1 and "different view" in p.stderr,(name,tool,p.stderr)
        results[name+"/"+tool]=p.stderr.strip()
(out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
print(results)
