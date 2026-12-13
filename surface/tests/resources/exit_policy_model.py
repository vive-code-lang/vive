"""Checked finite provider, built from inputs only, never expected observations."""


def source(case):
    opened, read, close = (case[key] for key in ('open', 'read', 'close'))
    for item in (opened, read, close):
        if len(item) != 1 or next(iter(item)) not in ('ok', 'err'):
            raise ValueError('expected one ok/err provider input')
        value = next(iter(item.values()))
        if value is not None and (type(value) is not int or not 0 <= value <= 63):
            raise ValueError('provider payload must be in 0..63')
    rd = next(iter(read.values()))
    if rd is None:
        raise ValueError('read requires a payload')
    acquire = ("return err" if "err" in opened else
               "set handle 1\n  pack resource handle\n  return ok")
    # The native adapter observes events separately. This model checks client
    # outcomes and Core custody only; it is not a model of C stdio.
    return f'''pub resource ExitResource handle:word

pub proc open_resource in resource?:ExitResource data?:word ok resource data err data
  locals handle:word
  set data {opened.get('err', 0)}
  {acquire}
end

pub proc read_resource in resource:ExitResource data?:word ok resource data err resource data
  set data {rd}
  return {'err' if 'err' in read else 'ok'}
end

pub proc finish_resource in resource:ExitResource data?:word ok data err data
  locals handle:word
  unpack resource handle
  set data {close.get('err', 0)}
  return {'err' if 'err' in close else 'ok'}
end
'''
