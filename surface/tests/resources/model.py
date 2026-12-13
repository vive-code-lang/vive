"""Checked finite-script cursor model; never reads a case's expected outcome.

The corpus identifies acquisition attempts by distinct starting offsets. This
model rejects ambiguous scripts instead of pretending to model global handles.
The client body is unchanged; only its imported provider is substituted.
"""


def source(data, case):
    if not data or any(not isinstance(n, int) or not 0 <= n <= 255 for n in data):
        raise ValueError('model requires a nonempty byte script')
    inputs = case['inputs']
    starts = inputs[::2]
    if len(set(starts)) != len(starts):
        raise ValueError('finite model requires distinct acquisition offsets')
    if len(starts) not in (1, 2) or len(inputs) != 2 * len(starts):
        raise ValueError('unsupported acquisition script')
    if any(not isinstance(n, int) or n < 0 or n > len(data) for n in inputs):
        raise ValueError('model input is outside its bounded file script')
    controls = case['controls']
    fail_open = controls.get('fail_open', 0)
    fail_close = controls.get('fail_close', 0)
    refuse = controls.get('try_refuse', 0)
    if fail_open not in (0, 1, 2) or fail_close not in (0, 1, 2) or refuse not in (0, 1):
        raise ValueError('unsupported refusal script')
    select = '\n'.join(f'  eq start {start} -> select_{i} lookup_{i}\nlookup_{i}:'
                       for i, start in enumerate(starts, 1)) + '\n  return err\n'
    for i in range(1, len(starts) + 1):
        select += f'select_{i}:\n  set id {i}\n  jump selected\n'
    read = '\n'.join(f'  eq position {i} -> byte_{i} test_{i}\ntest_{i}:' for i in range(len(data)))
    read += '\n  jump eof\n'
    for i, byte in enumerate(data):
        read += f'byte_{i}:\n  set item {byte}\n  jump read_done\n'
    return f'''pub resource Cursor id:word position:word remaining:word

pub proc cursor_open in start:word count:word cursor?:Cursor ok start count cursor err start count
  locals id:word position:word remaining:word
{select}selected:
  eq id {fail_open} -> refused acquired
acquired:
  set position start
  set remaining count
  pack cursor id position remaining
  return ok
refused:
  return err
end

pub proc cursor_next in cursor:Cursor item?:word ok cursor item err cursor
  locals id:word position:word remaining:word
  unpack cursor id position remaining
  eq remaining 0 -> eof read
read:
{read}read_done:
  add position position 1
  sub remaining remaining 1
  pack cursor id position remaining
  return ok
eof:
  pack cursor id position remaining
  return err
end

pub proc cursor_destroy in cursor:Cursor ok - err -
  locals id:word position:word remaining:word
  unpack cursor id position remaining
  eq id {fail_close} -> failed done
done:
  return ok
failed:
  return err
end

pub proc cursor_try_destroy in cursor:Cursor ok - err cursor
  locals id:word position:word remaining:word
  unpack cursor id position remaining
  {'jump retained' if refuse else f'eq id {fail_close} -> retained done'}
done:
  return ok
retained:
  pack cursor id position remaining
  return err
end
'''
