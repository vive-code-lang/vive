"""Both phases of comparator search belong to the exact deque that produced them."""
from pathlib import Path
import json
import subprocess
import sys

issuer,out=map(Path,sys.argv[1:])
out.mkdir()
cases={
    "probe": """fn bad left right:&Deque<word> take scan:DequeSearch<word>@left -> pending:DequeSearchProbe<word>@right item:&word@right ! scan
  invoke deque_search_probe(right, move scan, pending, item) ?
""",
    "answer": """fn bad left right:&Deque<word> take pending:DequeSearchProbe<word>@left, order:word -> scan:DequeSearch<word>@right ! pending
  return deque_search_answer(right, move pending, order)?
"""
}
results={}
for name,body in cases.items():
    src=out/(name+".vive")
    src.write_text("import std.owned_deque (Deque, DequeSearch, DequeSearchProbe, deque_search_answer, deque_search_probe)\n"
                   + body + "\n")
    bins=issuer/".lake/build/bin"
    for tool,args in [("check",[bins/"vive","check",src]),("export",[bins/"nativeC","export",src,"bad","vive_bad"])]:
        p=subprocess.run(args,text=True,capture_output=True)
        assert p.returncode==1 and "different view" in p.stderr,(name,tool,p.stderr)
        results[name+"/"+tool]=p.stderr.strip()
(out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
print(results)
