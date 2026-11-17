"""Candidate private ordinary phase loops; test recipes, not admission authority."""
from pathlib import Path

HEAD = '''module iteration_phase;
pub domain Count = 0..2;
pub domain Mode = 0..1;
pub domain Total = 0..2;
pub domain Code = 0..63;
domain Byte = 0..255;
domain Done = 0..0;
domain Tiny = 0..0;
resource WriterClean using close_clean;
resource WriterDirty using discard_dirty;
resource WriterUncertain using release_uncertain;
sum Queued { Ok(WriterDirty), Err(WriterClean,Code) }
sum WriteState { Cleaned(WriterClean), DirtyLeft(WriterDirty,Code), NoReceipt(WriterUncertain,Code) }
open_writer(index:Count)->Result[WriterClean,Code] = open_writer;
queue(take owner:WriterClean,a:Byte,b:Byte)->Queued = queue;
flush_outcome(take owner:WriterDirty)->WriteState = flush_outcome;
close_clean(take owner:WriterClean)->Result[Done,Code] = close_clean;
discard_dirty(take owner:WriterDirty)->Result[Done,Code] = discard_dirty;
release_uncertain(take owner:WriterUncertain)->Result[Done,Code] = release_unknown;
byte_for(i:Count,mode:Mode)->Byte {
  if mode==1 { if i==1 { checked := Tiny(i); } }
  return Byte(17+i);
}
'''
BODY = '''    match open_writer(i) {
      Err(code) => { return Err(code); }
      Ok(clean) => {
        match queue(clean,byte_for(i,mode),Byte(33+i)) {
          Err(returned,code) => {
            match close_clean(returned) {
              Ok(_) => { return Err(code); }
              Err(_) => { return Err(code); }
            }
          }
          Ok(dirty) => {
            match flush_outcome(dirty) {
              Cleaned(next) => {
                match close_clean(next) {
                  Err(code) => { return Err(code); }
                  Ok(_) => { total=total+1; if i==0 { continue; } }
                }
              }
              DirtyLeft(next,cause) => {
                match discard_dirty(next) {
                  Err(code) => { return Err(code); }
                  Ok(_) => { total=total+1; break; }
                }
              }
              NoReceipt(next,cause) => {
                match release_uncertain(next) {
                  Err(code) => { return Err(code); }
                  Ok(_) => { total=total+1; }
                }
              }
            }
          }
        }
      }
    }
'''


def source(treatment):
    start=HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] {\n  total:Total := 0;\n'
    if treatment=='count':
        return start+'  for i in 0..limit {\n'+BODY+'  }\n  return Ok(total);\n}\n'
    if treatment=='while':
        body=BODY.replace('if i==0 { continue; }','if i==0 { i=i+1; continue; }')
        return start+'  i:Count := 0;\n  while i<limit {\n'+body+'    i=i+1;\n  }\n  return Ok(total);\n}\n'
    if treatment=='unrolled':
        body=BODY.replace('break;','return Ok(total);').replace('if i==0 { continue; }','')
        for i in (0,1):
            start+='  if limit>'+str(i)+' {\n    i:Count := '+str(i)+';\n'+body+'  }\n'
        return start+'  return Ok(total);\n}\n'
    raise ValueError('count, while or unrolled required')


def native_provider():
    return Path(__file__).with_name('provider-native.vive').read_text()


def materialize(directory,treatment):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    (directory/'provider.vive').write_text(native_provider())
    (directory/'case.vive').write_text(source(treatment))
    return directory/'case.vive'


def negative_source(kind):
    text=source('count')
    if kind=='old-clean-after-queue':
        return text.replace('match flush_outcome(dirty) {','done := close_clean(clean);\n            match flush_outcome(dirty) {',1)
    if kind=='old-dirty-after-flush':
        return text.replace('Cleaned(next) => {','Cleaned(next) => { done := discard_dirty(dirty);',1)
    if kind=='wrong-selected-finalizer':
        return text.replace('match release_uncertain(next) {','match discard_dirty(next) {',1)
    if kind=='missing-selected-settlement':
        return text.replace('match discard_dirty(next) {\n                  Err(code) => { return Err(code); }\n                  Ok(_) => { total=total+1; break; }\n                }','break;',1)
    if kind=='value-mode':return text.replace('queue(take owner:WriterClean','queue(owner:WriterClean',1)
    if kind=='public-phase':return text.replace('resource WriterDirty','pub resource WriterDirty',1)
    if kind=='second-live-owner':return text.replace('match queue(clean,','match open_writer(i) { Ok(other) => { ignored := close_clean(other); } Err(_) => { return Err(0); } }\n        match queue(clean,',1)
    if kind=='nested-loop':return text.replace('  for i in 0..limit {','  for outer in 0..Count(1) {\n  for i in 0..limit {',1).replace('  }\n  return Ok(total);','  }\n  }\n  return Ok(total);',1)
    raise ValueError('unknown candidate refusal')
