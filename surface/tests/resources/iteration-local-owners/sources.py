"""Prospective loop-body ownership fixtures, no compiler/runtime execution."""
HEAD = '''module iteration_local;
pub domain Count = 0..3;
pub domain Mode = 0..4;
domain Byte = 0..63;
pub domain Total = 0..255;
pub domain Code = 0..63;
domain Done = 0..0;
domain Tiny = 0..0;
resource Reader using close_reader;
open_reader(index:Count)->Result[Reader,Code] = iteration_open;
read_reader(edit reader:Reader)->Result[Byte,Code] = iteration_read;
close_reader(take reader:Reader)->Result[Done,Code] = iteration_close;
'''
BODY = '''    match open_reader(i) {
      Err(code) => { return Err(code); }
      Ok(h) => {
        match read_reader(h) {
          Err(code) => {
            match close_reader(h) {
              Ok(_) => { return Err(code); }
              Err(_) => { return Err(code); }
            }
          }
          Ok(value) => {
            total = total+Total(value);
            if mode==3 { if i==1 { checked := Tiny(i); } }
            // Main explicit consuming settlement, both exits consume h.
            match close_reader(h) {
              Err(code) => { return Err(code); }
              Ok(_) => {
                if mode==4 { if i==1 { checked := Tiny(i); } }
                if mode==1 { if i==1 { break; } }
                if mode==2 { if i==1 { return Ok(total); } }
                if i==0 { continue; }
              }
            }
          }
        }
      }
    }
'''


def source(treatment):
    start = HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] {\n  total:Total := 0;\n'
    if treatment == 'count':
        return start+'  for i in 0..limit {\n'+BODY+'  }\n  return Ok(total);\n}\n'
    if treatment == 'while':
        body = BODY.replace('if i==0 { continue; }','if i==0 { i=i+1; continue; }')
        return start+'  i:Count := 0;\n  while i<limit {\n'+body+'    i=i+1;\n  }\n  return Ok(total);\n}\n'
    if treatment == 'unrolled':
        # Literal bound0..3 makes this a finite no-loop positive control, not
        # a cost comparison. Last-statement continue exits only its iteration.
        body = BODY.replace('break;', 'return Ok(total);').replace('                if i==0 { continue; }\n','')
        for index in (0,1,2):
            start += '  if limit>'+str(index)+' {\n    i:Count := '+str(index)+';\n'+body+'  }\n'
        return start+'  return Ok(total);\n}\n'
    raise ValueError('explicit count/while/unrolled required')


def reference_source(script):
    """Pure finite provider from INPUT controls only, never expected results."""
    if set(script) != {'open_error_at','read_error_at','close_error_at'} or any(type(v) is not int or not 0 <= v <= 4 for v in script.values()):
        raise ValueError('finite provider controls must be literal indices0..4;4=none')
    return f'''resource Reader handle:word
proc iteration_open in index:word reader?:Reader data?:word ok index reader data err index data
  locals handle:word
  eq index {script['open_error_at']} -> refused opened
opened:
  add handle index 101
  pack reader handle
  set data 0
  return ok
refused:
  set data 5
  return err
end
proc iteration_read in reader:Reader data?:word ok reader data err reader data
  locals handle:word index:word
  unpack reader handle
  sub index handle 101
  eq index {script['read_error_at']} -> refused read
read:
  sub data handle 100
  pack reader handle
  return ok
refused:
  set data 6
  pack reader handle
  return err
end
proc iteration_close in reader:Reader data?:word ok data err data
  locals handle:word index:word
  unpack reader handle
  sub index handle 101
  eq index {script['close_error_at']} -> refused closed
closed:
  set data 0
  return ok
refused:
  set data 7
  return err
end
'''


def negative_source(kind):
    prefix = HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] {\n  for i in 0..limit {\n    match open_reader(i) {\n      Err(code) => { return Err(code); }\n      Ok(h) => { '
    tails = {
        'leak-back': 'seen := read_reader(h);',
        'leak-break': 'break;',
        'leak-continue': 'continue;',
        'leak-return': 'return Ok(0);',
        'old-use': 'done := close_reader(h); again := read_reader(h);',
        'second-owner': 'match open_reader(i) { Err(_) => { done := close_reader(h); } Ok(extra) => { other := close_reader(extra); done := close_reader(h); } }',
    }
    if kind in tails:
        return prefix+tails[kind]+' }\n    }\n  }\n  return Ok(0);\n}\n'
    text = source('count')
    if kind == 'incoming-owner': return text.replace('pub run(limit:', 'run(edit parent:Reader,limit:',1)
    if kind == 'pending': return text.replace('resource Reader using close_reader;','resource Reader;')
    if kind == 'value-mode': return text.replace('read_reader(edit reader:Reader)','read_reader(reader:Reader)')
    if kind == 'stored-result': return text.replace('    match open_reader(i) {','    stored := open_reader(i);\n    match stored {',1)
    if kind == 'using-body': return HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] { for i in 0..limit { using keep h := open_reader(i); done := close_reader(h); } return Ok(0); }\n'
    if kind == 'public-count-family': return text.replace('resource Reader using','pub resource Reader using')
    helper = '\nbalanced(index:Count)->Count { match open_reader(index) { Err(_) => { return 0; } Ok(h) => { done := close_reader(h); return 1; } } }\n'
    if kind == 'acquiring-helper-body': return HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] { for i in 0..limit { used := balanced(i); } return Ok(0); }\n'+helper
    if kind == 'acquiring-while-condition': return HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] { while balanced(0)>0 {} return Ok(0); }\n'+helper
    if kind == 'nested-endpoint': return HEAD+'\npub run(limit:Count,mode:Mode)->Result[Total,Code] { for i in 0..limit { for j in 0..balanced(i) {} } return Ok(0); }\n'+helper
    raise ValueError('unknown frozen negative')
