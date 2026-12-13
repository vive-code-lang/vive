"""Exercise two actual slice roots and reject changes of identity on each checker path."""
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
issuer, out = map(Path, sys.argv[1:])
out.mkdir()
source = here/"scopes.vive"
body = source.read_text()
bins = issuer/".lake/build/bin"

def invoke(argv):
    return subprocess.run(argv,text=True,capture_output=True)

def success(argv):
    result = invoke(argv)
    assert result.returncode == 0, (argv,result.stderr)
    return result.stdout.strip()

def refused(argv, reason):
    result = invoke(argv)
    assert result.returncode == 1 and reason in result.stderr,(argv,reason,result.stderr)
    return result.stderr.strip()

checked = success([bins/"vive","check",source])
reference = success([bins/"vive","run",source])
assert json.loads(reference) == {"status":"ok","result":511}, reference
exported = success([bins/"nativeC","export",source,"main","vive_scopes"])
assert 'vive_scopes' in exported
(out/"scopes.c").write_text(exported+'\n')
(out/"host.c").write_text('#include <assert.h>\n#include "scopes.c"\nint main(void) { uint64_t result = 0; assert(vive_scopes(&result) && result == 511); }\n')
success([os.environ["CC"],"-O2","-fsanitize=address,undefined","-fno-sanitize-recover=all",
         "-I",issuer/"runtime",out/"host.c","-o",out/"scopes"])
success([out/"scopes"])
# The sibling descriptors may cover identical bytes. The pair still names its
# ordered slot identities; reversing it or releasing either parent is invalid.
cases = {
    "reversed-call": ("call read_pair a b pos result", "call read_pair b a pos result",
                      "different ordered pair of views"),
    "wrong-field": ("  pack pos left right","  pack pos right left","paired field belongs to a different view"),
    "drop-first": ("call read_pair a b pos result else bad_b","drop a\n  call read_pair a b pos result else bad_b",
                   "live read span or reference"),
    "drop-second": ("call read_pair a b pos result else bad_b","drop b\n  call read_pair a b pos result else bad_b",
                    "live read span or reference"),
}
errors = {}
for name,(target,replacement,reason) in cases.items():
    path=out/(name+".vive")
    assert body.count(target)==1
    path.write_text(body.replace(target,replacement))
    for tool,args in (("check",[bins/"vive","check",path]),("export",[bins/"nativeC","export",path,"main","vive_bad"])):
        errors[name+"/"+tool]=refused(args,reason)
summary=dict(source=success(["git","-C",here,"rev-parse","HEAD"]),issuer=success(["git","-C",issuer,"rev-parse","HEAD"]),
             checked=checked,reference=reference,errors=errors)
(out/"qualification.json").write_text(json.dumps(summary,indent=2)+'\n')
print(summary)
