"""Pure finite callback inputs. No expected results or native event observations."""
from pathlib import Path

SCRIPTS = {'clean':0,'queue-error-zero':1,'dirty-left-seven':2,
           'no-receipt-zero':3,'release-error-seven':4,
           'no-receipt-code64-release-error-seven':5}


def source(script):
    if set(script)!={'second'} or script['second'] not in SCRIPTS:
        raise ValueError('exact independently frozen second-instance script required')
    kind=SCRIPTS[script['second']]
    tag=1 if kind==2 else 2 if kind>=3 else 0
    code=7 if kind==2 else 64 if kind==5 else 0
    queue_branch='eq handle '+str(101 if kind==1 else 999)+' -> refused queued'
    release_branch='eq handle '+str(101 if kind>=4 else 999)+' -> refused released'
    raw=f'''
proc raw_open in index:word handle?:word data?:word ok index handle data err index data
  add handle index 100
  set data 0
  return ok
end
proc raw_queue in handle:word a:word b:word data?:word ok handle a b data err handle a b data
  {queue_branch}
queued:
  set data 0
  return ok
refused:
  set data 0
  return err
end
proc raw_outcome in handle:word tag?:word code?:word ok handle tag code err -
  eq handle 101 -> scripted normal
normal:
  set tag 0
  set code 0
  return ok
scripted:
  set tag {tag}
  set code {code}
  return ok
end
proc raw_close in handle:word data?:word ok data err data
  drop handle
  set data 0
  return ok
end
proc raw_discard in handle:word data?:word ok data err data
  drop handle
  set data 0
  return ok
end
proc raw_release in handle:word data?:word ok data err data
  {release_branch}
released:
  drop handle
  set data 0
  return ok
refused:
  drop handle
  set data 7
  return err
end
'''
    facade=Path(__file__).with_name('provider-native.vive').read_text()
    lines=[line for line in facade.splitlines(keepends=True) if not line.startswith('private foreign ')]
    return ''.join(lines)+raw
