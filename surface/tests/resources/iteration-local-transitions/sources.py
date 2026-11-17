"""Prospective direct same-family stored transition matches; fixtures only."""
import importlib.util
from pathlib import Path
ROOT = Path(__file__).resolve().parents[4]
HEAD = '''module iteration_transition;
pub domain Count = 0..3;
pub domain Mode = 0..3;
domain Kind = 0..1;
domain Byte = 0..255;
pub domain Total = 0..255;
pub domain Code = 0..63;
domain Done = 0..0;
domain Tiny = 0..0;
resource Reader using close_reader;
sum Step { Data(Reader,Byte), End(Reader), Fault(Reader,Code) }
open_reader(index:Count)->Result[Reader,Code] = iteration_open;
step_reader(take reader:Reader,kind:Kind)->Step = iteration_step;
close_reader(take reader:Reader)->Result[Done,Code] = iteration_close;
kind_for(i:Count,mode:Mode)->Kind {
  if i==1 {
    if mode==1 { return 1; }
    if mode==2 { return Kind(Tiny(i)); }
  }
  return 0;
}
'''
BODY = '''    match open_reader(i) {
      Err(code) => { return Err(code); }
      Ok(h) => {
        match step_reader(h,kind_for(i,mode)) {
          Data(next,value) => {
            total = total+Total(value);
            if mode==3 { if i==1 { checked := Tiny(i); } }
            match close_reader(next) {
              Err(code) => { return Err(code); }
              Ok(_) => { if i==0 { continue; } }
            }
          }
          End(next) => {
            match close_reader(next) {
              Err(code) => { return Err(code); }
              Ok(_) => { break; }
            }
          }
          Fault(next,code) => {
            match close_reader(next) {
              Ok(_) => { return Err(code); }
              Err(_) => { return Err(code); }
            }
          }
        }
      }
    }
'''
STEP_DECL = 'sealed variant ReaderStep = Data reader:Reader value:word | End reader:Reader | Fault reader:Reader code:word\n'
STEP_PROC = '''
# Both represented read exits become a successful stored owning result.
# kind1 maps a successful callback to End, discarding its byte: test adapter policy,
# not real EOF. Fault retains the Reader on represented read refusal.
proc iteration_step in reader:Reader kind:word state?:ReaderStep ok kind state err kind
  locals data:word
  call iteration_read reader data -> read_ok read_error
read_ok:
  eq kind 1 -> ended data_ready
ended:
  drop data
  inject state End reader
  return ok
data_ready:
  inject state Data reader data
  return ok
read_error:
  inject state Fault reader data
  return ok
end
'''


def base(repo=ROOT):
    path=Path(repo)/'surface/tests/resources/iteration-local-owners/sources.py'
    spec=importlib.util.spec_from_file_location('_transition_reader_base',path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module


def source(treatment):
    start=HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] {\n  total:Total := 0;\n'
    if treatment=='count':
        return start+'  for i in 0..limit {\n'+BODY+'  }\n  return Ok(total);\n}\n'
    if treatment=='while':
        body=BODY.replace('if i==0 { continue; }','if i==0 { i=i+1; continue; }')
        return start+'  i:Count := 0;\n  while i<limit {\n'+body+'    i=i+1;\n  }\n  return Ok(total);\n}\n'
    if treatment=='unrolled':
        body=BODY.replace('break;','return Ok(total);').replace('if i==0 { continue; }','')
        for index in (0,1,2):
            start+='  if limit>'+str(index)+' {\n    i:Count := '+str(index)+';\n'+body+'  }\n'
        return start+'  return Ok(total);\n}\n'
    raise ValueError('explicit count/while/unrolled required')


def stored_provider(text):
    before='resource Reader handle:word\n'
    if text.count(before)!=1:
        raise ValueError('one exact Reader physical declaration required')
    return text.replace(before,before+STEP_DECL,1)+STEP_PROC


def native_provider(repo=ROOT):
    return stored_provider((Path(repo)/'surface/tests/resources/iteration-local-owners/provider-native.vive').read_text())


def reference_provider(script,repo=ROOT):
    return stored_provider(base(repo).reference_source(script))


def negative_source(kind):
    text=source('count')
    if kind=='old-name-after-transition':
        return text.replace('total = total+Total(value);','done := close_reader(h);\n            total = total+Total(value);',1)
    if kind=='missing-selected-settlement':
        return text.replace('End(next) => {\n            match close_reader(next) {\n              Err(code) => { return Err(code); }\n              Ok(_) => { break; }\n            }\n          }','End(next) => { break; }',1)
    if kind=='wrong-value-mode':return text.replace('step_reader(take reader:Reader','step_reader(reader:Reader',1)
    if kind=='wrong-edit-mode':return text.replace('step_reader(take reader:Reader','step_reader(edit reader:Reader',1)
    if kind=='scalar-first':return text.replace('Data(Reader,Byte)','Data(Byte,Reader)',1).replace('Data(next,value)','Data(value,next)',1)
    if kind=='owner-free-arm':return text.replace('End(Reader)','End',1).replace('End(next) => {\n            match close_reader(next) {\n              Err(code) => { return Err(code); }\n              Ok(_) => { break; }\n            }\n          }','End => { break; }',1)
    if kind=='stored-binding':return text.replace('match step_reader(h,kind_for(i,mode)) {','stored := step_reader(h,kind_for(i,mode));\n        match stored {',1)
    if kind=='nested-body':return text.replace('  for i in 0..limit {','  for outer in 0..Count(1) {\n  for i in 0..limit {',1).replace('  }\n  return Ok(total);','  }\n  }\n  return Ok(total);',1)
    raise ValueError('unknown frozen neighbor')
