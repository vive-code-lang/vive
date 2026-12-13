"""Finite Core provider from inputs only; no physical file/event model."""


def provider_arguments(case):
    controls = []
    for name in ('open_outer', 'open_inner', 'read', 'close_outer', 'close_inner'):
        outcome = case['provider'][name]
        controls.extend([int('err' in outcome), next(iter(outcome.values())) or 0])
    return [*case['inputs'], *controls, *case['provider']['bytes']]


def source(provider):
    for field in ('open_outer', 'open_inner', 'read', 'close_outer', 'close_inner'):
        value = provider[field]
        if len(value) != 1 or next(iter(value)) not in ('ok', 'err'):
            raise ValueError('one explicit ordinary provider outcome required')
        payload = next(iter(value.values()))
        if payload is None and ('err' in value or field.startswith('close_')):
            raise ValueError('refusal and finalizer outcomes need a payload')
        if 'ok' in value and not field.startswith('close_') and payload is not None:
            raise ValueError('acquisition/read success payload comes from the handle/file')
        if payload is not None and (type(payload) is not int or not 0 <= payload < 2**64):
            raise ValueError('provider payload must fit a word')
    data = ['pub resource Lease handle:word']
    for name, handle in [('outer', 1), ('inner', 2)]:
        outcome = provider['open_' + name]
        body = 'return err' if 'err' in outcome else f'set handle {handle}\n  pack owner handle\n  return ok'
        data.append(f'''pub proc open_{name} in owner?:Lease data?:word ok owner data err data
  locals handle:word
  set data {outcome.get('err', 0)}
  {body}
end''')
    read = provider['read']
    values = [read['err']] * 2 if 'err' in read else provider['bytes']
    if len(values) != 2 or any(type(n) is not int or not 0 <= n <= 255 for n in provider['bytes']):
        raise ValueError('two physical byte inputs required')
    data.append(f'''pub proc read in owner:Lease data?:word ok owner data err owner data
  locals handle:word
  unpack owner handle
  eq handle 1 -> outer inner
outer:
  set data {values[0]}
  jump done
inner:
  set data {values[1]}
done:
  pack owner handle
  return {'err' if 'err' in read else 'ok'}
end''')
    a, b = provider['close_outer'], provider['close_inner']
    data.append(f'''pub proc finish in owner:Lease data?:word ok data err data
  locals handle:word
  unpack owner handle
  eq handle 1 -> outer inner
outer:
  set data {next(iter(a.values()))}
  return {'err' if 'err' in a else 'ok'}
inner:
  set data {next(iter(b.values()))}
  return {'err' if 'err' in b else 'ok'}
end''')
    return '\n\n'.join(data) + '\n'
