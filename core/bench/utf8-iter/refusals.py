"""Attempt scalar forgery, cursor substitution and retargeting at both public entry points."""
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
core=here.parents[1]
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
fixtures={
'forge_scalar':('private',"""pub proc bad(arg:word, scalar?:Utf8Scalar) ok = scalar err =
  locals code:word
  set code 55296
  pack scalar code
  return ok
end"""),
'byte_as_chars':('Utf8Chars',"""pub proc bad(text:ref<Utf8String>, iter:Utf8ByteIter@text, ch?:Utf8Scalar) ok = ch err =
  call utf8_chars_next text iter ch ?
  return ok
end"""),
'retarget':('different view',"""pub proc bad(a:ref<Utf8String>, b:ref<Utf8String>, iter:Utf8Chars@a, ch?:Utf8Scalar) ok = ch err =
  call utf8_chars_next_back b iter ch ?
  return ok
end""")}
results={}
for name,(reason,body) in fixtures.items():
    source=out/(name+'.vive')
    source.write_text("import std.utf8_view (Utf8ByteIter, Utf8Chars, utf8_chars_next, utf8_chars_next_back)\n"
                      "import std.utf8 (Utf8String)\nimport std.utf8_scalar (Utf8Scalar)\n" + body + "\n")
    bins=issuer/'.lake/build/bin'
    for mode,args in [('check',[bins/'vive','check',source]),('export',[bins/'nativeC','export',source,'bad','vive_bad'])]:
        p=subprocess.run(args,capture_output=True,text=True)
        assert p.returncode==1 and reason.lower() in p.stderr.lower(),(mode,name,p.stderr)
        results[name+'/'+mode]=p.stderr.strip()
(out/'results.json').write_text(json.dumps(results,indent=2)+'\n');print(results)
