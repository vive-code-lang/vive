"""Scripted checked Core values/custody only; no native sink/event claims.

source(provider) consumes only explicit provider controls, never client cases,
expected scores, compiler output or the emitted client. flush_results contains
zero, one or two outcomes; open, queue, close and discard are explicit outcomes.
Each outcome is exactly {'ok': 0} or {'err': Code}. The initial eight controls
use successful open/queue. Extra ordinary arms are supported but unqualified.
"""


def _outcome(value):
    if type(value) is not dict or len(value) != 1:
        raise ValueError('one explicit outcome required')
    tag, payload = next(iter(value.items()))
    if tag not in ('ok', 'err') or type(payload) is not int or not 0 <= payload <= 63:
        raise ValueError('outcome requires ok/err with an integer Code')
    if tag == 'ok' and payload != 0:
        raise ValueError('success data must be zero')
    return tag, payload


def provider_inputs(case):
    """Adapt authored stimulus fields only; deliberately never read expected."""
    flushes = []
    for outcome in case['flush_results']:
        if outcome == 'Ok':
            flushes.append({'ok': 0})
        elif type(outcome) is dict and set(outcome) == {'Err'}:
            flushes.append({'err': outcome['Err']})
        else:
            raise ValueError('explicit authored flush stimulus required')
    terminal = case['terminal']
    controls = {'close': {'ok': 0}, 'discard': {'ok': 0}}
    if terminal not in ('close:Ok', 'discard:Ok'):
        if type(terminal) is not dict or len(terminal) != 1:
            raise ValueError('explicit authored terminal stimulus required')
        name, code = next(iter(terminal.items()))
        if name not in ('close:Err', 'discard:Err'):
            raise ValueError('known terminal error stimulus required')
        controls[name.split(':')[0]] = {'err': code}
    result = {'open': {'ok': 0}, 'queue': {'ok': 0}, 'flush_results': flushes, **controls}
    for name in ('open', 'queue', 'close', 'discard'):
        _outcome(result[name])
    for outcome in flushes:
        _outcome(outcome)
    return result


def source(provider):
    if type(provider) is not dict or set(provider) != {'open', 'queue', 'flush_results', 'close', 'discard'}:
        raise ValueError('complete explicit provider fields required')
    outcomes = {name: _outcome(provider[name]) for name in ('open', 'queue', 'close', 'discard')}
    flushes = provider['flush_results']
    if type(flushes) is not list or len(flushes) > 2:
        raise ValueError('at most two explicit flush outcomes required')
    flushes = [_outcome(value) for value in flushes]
    blocks = ['resource Clean handle:word\nresource Dirty handle:word a:word b:word attempt:word']
    tag, value = outcomes['open']
    body = 'return err' if tag == 'err' else 'set handle 17\n  pack owner handle\n  return ok'
    blocks.append(f'''proc open_writer in owner?:Clean data?:word ok owner data err data
  locals handle:word
  set data {value}
  {body}
end''')
    tag, value = outcomes['queue']
    body = ('pack owner handle\n  return err' if tag == 'err' else
            'add qa a 0\n  add qb b 0\n  set attempt 0\n  drop data\n  pack next handle qa qb attempt\n  return ok')
    blocks.append(f'''proc queue in owner:Clean a:word b:word next?:Dirty data?:word ok a b next err owner a b data
  locals handle:word qa:word qb:word attempt:word
  unpack owner handle
  set data {value}
  {body}
end''')
    flush = ['''proc flush in owner:Dirty next?:Clean data?:word ok next err owner data
  locals handle:word qa:word qb:word attempt:word
  unpack owner handle qa qb attempt
  eq attempt 0 -> first check_second
check_second:
  eq attempt 1 -> second exhausted''']
    for i, name in enumerate(('first', 'second')):
        tag, value = flushes[i] if i < len(flushes) else ('err', 63)
        finish = ('drop data\n  drop qa\n  drop qb\n  drop attempt\n  pack next handle\n  return ok' if tag == 'ok' else
                  'add attempt attempt 1\n  pack owner handle qa qb attempt\n  return err')
        flush.append(f'{name}:\n  set data {value}\n  {finish}')
    flush.append('''exhausted:
  set data 63
  pack owner handle qa qb attempt
  return err
end''')
    blocks.append('\n'.join(flush))
    for name, kind, control in (('close_clean', 'Clean', 'close'), ('discard_dirty', 'Dirty', 'discard')):
        tag, value = outcomes[control]
        fields = 'handle' if kind == 'Clean' else 'handle qa qb attempt'
        locals_ = 'handle:word' if kind == 'Clean' else 'handle:word qa:word qb:word attempt:word'
        disposal = '' if kind == 'Clean' else '\n  drop qa\n  drop qb\n  drop attempt'
        blocks.append(f'''proc {name} in owner:{kind} data?:word ok data err data
  locals {locals_}
  unpack owner {fields}
  drop handle{disposal}
  set data {value}
  return {tag}
end''')
    return '\n\n'.join(blocks) + '\n'
