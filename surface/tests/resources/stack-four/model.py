"""Independent finite Core provider from inputs only; no physical event model."""

_NAMES = ('a', 'b', 'c', 'd')
_FIELDS = {'bytes'} | {f'{verb}_{name}' for verb in ('open', 'read', 'close') for name in _NAMES}
_WORD_MAX = (1 << 64) - 1


def _validated(provider):
    if type(provider) is not dict or set(provider) != _FIELDS:
        raise ValueError('complete four-owner provider fields required, without extra fields')
    values = provider['bytes']
    if type(values) is not list or len(values) != 4 or any(
            type(value) is not int or not 0 <= value <= 255 for value in values):
        raise ValueError('four actual physical byte integers required')
    outcomes = {}
    for verb in ('open', 'read', 'close'):
        for name in _NAMES:
            field = f'{verb}_{name}'
            outcome = provider[field]
            if type(outcome) is not dict or len(outcome) != 1:
                raise ValueError(f'{field} requires one explicit ordinary outcome')
            tag, payload = next(iter(outcome.items()))
            if tag not in ('ok', 'err'):
                raise ValueError(f'{field} requires ok or err')
            if tag == 'ok' and verb != 'close':
                if payload is not None:
                    raise ValueError(f'{field} success comes from the fixed identity or file byte')
                payload = 0
            elif type(payload) is not int or not 0 <= payload <= _WORD_MAX:
                raise ValueError(f'{field} payload must be an actual unsigned word integer')
            outcomes[field] = tag, payload
    return values, outcomes


def native_args(provider):
    """Return 28 decimal controls: bytes4, then open/read/close flag+payload pairs."""
    values, outcomes = _validated(provider)
    result = list(values)
    for verb in ('open', 'read', 'close'):
        for name in _NAMES:
            tag, payload = outcomes[f'{verb}_{name}']
            result.extend((int(tag == 'err'), payload))
    return [str(value) for value in result]


def core(provider):
    """Render checked-provider input shape only, independently of all oracles."""
    values, outcomes = _validated(provider)
    blocks = ['resource Lease handle:word']
    for handle, name in enumerate(_NAMES, 1):
        tag, payload = outcomes[f'open_{name}']
        body = ('return err' if tag == 'err' else
                f'set handle {handle}\n  pack owner handle\n  return ok')
        blocks.append(f'''proc open_{name} in owner?:Lease data?:word ok owner data err data
  locals handle:word
  set data {payload}
  {body}
end''')

    # An unknown ID must not alias D. Retain that exact identity on read refusal;
    # the explicit out-of-domain error also prevents a valid Source result.
    dispatch = '''  eq handle 1 -> selected_a test_b
test_b:
  eq handle 2 -> selected_b test_c
test_c:
  eq handle 3 -> selected_c test_d
test_d:
  eq handle 4 -> selected_d unknown'''
    read = ['''proc read in owner:Lease data?:word ok owner data err owner data
  locals handle:word
  unpack owner handle''', dispatch]
    for index, name in enumerate(_NAMES):
        tag, payload = outcomes[f'read_{name}']
        read.append(f'''selected_{name}:
  set data {values[index] if tag == 'ok' else payload}
  pack owner handle
  return {tag}''')
    read.append(f'''unknown:
  set data {_WORD_MAX}
  pack owner handle
  return err
end''')
    blocks.append('\n'.join(read))

    finish = ['''proc finish in owner:Lease data?:word ok data err data
  locals handle:word
  unpack owner handle''', dispatch]
    for name in _NAMES:
        tag, payload = outcomes[f'close_{name}']
        finish.append(f'''selected_{name}:
  set data {payload}
  return {tag}''')
    finish.append(f'''unknown:
  set data {_WORD_MAX}
  return err
end''')
    blocks.append('\n'.join(finish))
    return '\n\n'.join(blocks) + '\n'
