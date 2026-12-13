"""Attempt to forge, discard, alias, or use the absent owner of an exclusive text range."""
from pathlib import Path
import json,subprocess as sp,sys
here=Path(__file__).resolve().parent;issuer,out=map(Path,sys.argv[1:]);out.mkdir()
bins=issuer/'.lake/build/bin'
cases={
'forged-range':('private',"""import std.utf8 (Utf8String, Utf8StrMut)
pub proc bad in text:Utf8String first:word stop:word view?:Utf8StrMut ok view err -
  pack view text first stop
  return ok
end
"""),
'lost-owner':('no implicit disposer',"""import std.utf8 (Utf8StrMut)
pub proc bad in view:Utf8StrMut ok - err -
  drop view
  return ok
end
"""),
'live-string-loan':('live read span or reference',(here/'live-string-loan.vive').read_text()),
'moved-string':('\'text\' is not definitely live (possibly moved, dropped, or uninitialized)',"""import std.utf8 (Utf8String, Utf8StrMut, utf8_string_as_mut_str, utf8_string_len, utf8_mut_str_finish)
pub proc bad in text:Utf8String length?:word ok text length err text
  locals edit:Utf8StrMut loan:ref<Utf8String>
  call utf8_string_as_mut_str text edit else refused
  ref.local loan text
  call utf8_string_len loan length else faulted
  drop loan
  call utf8_mut_str_finish edit text ?
  return ok
refused:
  return err
faulted:
  fault
end
""")}
outcomes={}
for name,(expected,body) in cases.items():
    path=out/(name+'.vive')
    path.write_text(body)
    for label,args in [('check',[bins/'vive','check',path]),('reference',[bins/'nativeC','reference',path,'bad']),('export',[bins/'nativeC','export',path,'bad','vive_bad'])]:
        proc=sp.run(args,capture_output=True,text=True)
        outcomes[name+'-'+label]=dict(status=proc.returncode,message=proc.stderr.strip())
(out/'diagnostics.json').write_text(json.dumps(outcomes,indent=2)+'\n')
for name,(expected,body) in cases.items():
    for route in ['check','reference','export']:
        row=outcomes[name+'-'+route];reason=row['message'].partition(': ')[2].lower()
        assert row['status'] and expected in reason,(name,route,reason)
(out/'qualification.json').write_text(json.dumps(dict(cases=len(cases),routes=len(outcomes),diagnostics=outcomes),indent=2)+'\n');print(len(outcomes),'rejected exclusive-owner operations')
