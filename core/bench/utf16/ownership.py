"""Exercise the private UTF-16 representation and both the owner and identity of an encoder's loan."""
from pathlib import Path
import json, subprocess as sp, sys
issuer,out=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/'.lake/build/bin'
cases={
'forged-unit':('private', """import std.utf16_unit (Utf16Unit)
pub proc bad in lo:u8 hi:u8 unit?:Utf16Unit ok unit err -
  pack unit lo hi
  return ok
end
"""),
'crossed-text':('different view', (Path(__file__).resolve().parent/'crossed-text.vive').read_text()),
'crossed-clone':('different view', """import std.utf8 (Utf8String)
import std.utf8_view (Utf16Encoding, utf16_encode_clone)
pub proc bad in a:ref<Utf8String> b:ref<Utf8String> original:Utf16Encoding@a result?:word ok = result err =
  locals copy:Utf16Encoding@b
  call utf16_encode_clone a original copy else refused
  drop copy
  set result 1
  return ok
refused:
  return err
end
"""),
'dropped-owner':('live read span or reference', """import std.utf8 (Utf8String)
import std.utf8_view (Utf16Encoding, Utf8Str, utf8_as_str, utf8_str_encode_utf16)
pub proc bad in text:Utf8String result?:word ok result err text
  locals root:ref<Utf8String> view:Utf8Str@root iter:Utf16Encoding@root
  ref.local root text
  call utf8_as_str root view else empty
  call utf8_str_encode_utf16 root view iter else lose_view
  drop view
  drop text
  drop iter
  drop root
  set result 1
  return ok
lose_view:
  drop view
empty:
  drop root
  return err
end
""")}
rows={}
for name,(reason,body) in cases.items():
    path=out/(name+'.vive');path.write_text(body)
    for role,args in [('check',[bins/'vive','check',path]),('reference',[bins/'nativeC','reference',path,'bad']),('export',[bins/'nativeC','export',path,'bad','vive_bad'])]:
        r=sp.run(args,capture_output=True,text=True);message=r.stderr.strip()
        rows[name+'-'+role]=dict(status=r.returncode,message=message)
(out/'diagnostics.json').write_text(json.dumps(rows,indent=2)+'\n')
for name,(reason,_) in cases.items():
    for role in ['check','reference','export']:
        row=rows[name+'-'+role];assert row['status']!=0 and reason in row['message'].partition(': ')[2].lower(),(name,role,row)
(out/'qualification.json').write_text(json.dumps(dict(cases=len(cases),routes=len(rows),diagnostics=rows),indent=2)+'\n');print(len(rows),'checked refusals')
