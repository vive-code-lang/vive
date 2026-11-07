"""Check that a substring loan excludes editing its source through either range API."""
from pathlib import Path
import json
import os
import sys

from check import HERE, run
import subprocess


def qualify(issuer,out):
    out.mkdir()
    base = (HERE/"self-append.vive").read_text()
    reports = {}
    for name,call in (("insert","utf8_string_insert_str text 0 source view"),("replace","utf8_string_replace_range text 0 0 source view")):
        source=out/("borrowed-"+name+".vive")
        source.write_text(base.replace("../../std/utf8_view.vive",os.path.relpath(HERE/"../../std/utf8_view.vive",out)).replace("utf8_string_push_str text source view",call))
        bins=issuer/".lake/build/bin"
        row={}
        for entry,argv in (("check",[bins/"vive","check",source]),("reference",[bins/"nativeC","reference",source,"self_append"]),("export",[bins/"nativeC","export",source,"self_append","bad"])):
            p=subprocess.run(argv,capture_output=True,text=True)
            (out/(name+"-"+entry+".stderr")).write_text(p.stderr)
            assert p.returncode==1 and not p.stdout and "live read span or reference" in p.stderr,(name,entry,p.stdout,p.stderr)
            row[entry]=p.stderr.strip()
        reports[name]=row
    q=dict(source=run(["git","-C",HERE,"rev-parse","HEAD"]).stdout.strip(),issuer=run(["git","-C",issuer,"rev-parse","HEAD"]).stdout.strip(),refused=reports)
    (out/"qualification.json").write_text(json.dumps(q,indent=2)+"\n")
    print("Both live-source mutations refused at all three entry points")


if __name__=="__main__":
    qualify(*map(Path,sys.argv[1:]))
