"""Known-prefix checked Core custody/data model; no file/event observation.

Only explicit actions are consumed. Source and frozen expected rows are never
read. The private Dirty queue has head/tail, remaining extent and position:
prefix progress moves the second actual Source byte into head, clears tail,
advances position and keeps the exact handle under the Dirty nominal.
"""


def _code(value):
    if type(value) is not int or not 0 <= value <= 63:
        raise ValueError('Code must be an integer in 0..63, not bool')
    return value


def _terminal(value):
    if type(value) is not dict or len(value) != 1:
        raise ValueError('one explicit terminal outcome required')
    tag, payload = next(iter(value.items()))
    if tag not in ('ok', 'err'):
        raise ValueError('terminal tag must be ok or err')
    _code(payload)
    if tag == 'ok' and payload != 0:
        raise ValueError('terminal success payload must be zero')
    return tag, payload


def _actions(actions):
    if type(actions) is not dict or set(actions) != {'flush', 'close', 'discard'}:
        raise ValueError('exact flush/close/discard action fields required')
    flush = actions['flush']
    if type(flush) is not list or not 1 <= len(flush) <= 2:
        raise ValueError('one prefix and at most one follow-up action required')
    first = flush[0]
    if type(first) is not dict or set(first) != {'write_prefix', 'then_err'}:
        raise ValueError('first action must explicitly write prefix then stop')
    if type(first['write_prefix']) is not int or first['write_prefix'] != 1:
        raise ValueError('only a one-byte prefix is admitted')
    prefix_code = _code(first['then_err'])
    second = None
    if len(flush) == 2:
        item = flush[1]
        if type(item) is not dict:
            raise ValueError('follow-up action must be an object')
        if set(item) == {'prewrite_err'}:
            second = ('err', _code(item['prewrite_err']))
        elif set(item) == {'write_remaining', 'then_ok'}:
            if item['write_remaining'] is not True or type(item['then_ok']) is not int or item['then_ok'] != 0:
                raise ValueError('completion requires true write_remaining and integer zero success')
            second = ('ok', 0)
        else:
            raise ValueError('follow-up must be complete remaining or pre-write refusal')
    return prefix_code, second, _terminal(actions['close']), _terminal(actions['discard'])


def source(actions):
    """Render explicit scalar data transitions and exact ordinary owner masks."""
    first_code, second, close, discard = _actions(actions)
    blocks = ['''resource Clean handle:word
resource Dirty handle:word head:word tail:word remaining:word position:word attempt:word

proc open_writer in owner?:Clean data?:word ok owner data err data
  locals handle:word
  set handle 17
  set data 0
  pack owner handle
  return ok
end

proc queue in owner:Clean a:word b:word next?:Dirty data?:word ok a b next err owner a b data
  locals handle:word head:word tail:word remaining:word position:word attempt:word
  unpack owner handle
  add head a 0
  add tail b 0
  set remaining 2
  set position 0
  set attempt 0
  pack next handle head tail remaining position attempt
  return ok
end''']
    followup = ('''  drop head
  drop tail
  drop remaining
  drop position
  drop attempt
  pack next handle
  return ok''' if second is not None and second[0] == 'ok' else
                f'''  set data {second[1] if second is not None else 63}
  add attempt attempt 1
  pack owner handle head tail remaining position attempt
  return err''')
    blocks.append(f'''proc flush in owner:Dirty next?:Clean data?:word ok next err owner data
  locals handle:word head:word tail:word remaining:word position:word attempt:word
  unpack owner handle head tail remaining position attempt
  eq handle 17 -> dispatch invalid
dispatch:
  eq attempt 0 -> prefix_count second_attempt
prefix_count:
  eq remaining 2 -> prefix_position invalid
prefix_position:
  eq position 0 -> prefix invalid
prefix:
  drop head
  move tail head
  set tail 0
  set remaining 1
  set position 1
  set attempt 1
  set data {first_code}
  pack owner handle head tail remaining position attempt
  return err
second_attempt:
  eq attempt 1 -> suffix_count invalid
suffix_count:
  eq remaining 1 -> suffix_position invalid
suffix_position:
  eq position 1 -> suffix invalid
suffix:
{followup}
invalid:
  set data 63
  pack owner handle head tail remaining position attempt
  return err
end''')
    for name, kind, outcome in (('close_clean', 'Clean', close), ('discard_dirty', 'Dirty', discard)):
        tag, code = outcome
        fields = 'handle' if kind == 'Clean' else 'handle head tail remaining position attempt'
        locals_ = 'handle:word' if kind == 'Clean' else 'handle:word head:word tail:word remaining:word position:word attempt:word'
        drop = '\n'.join('  drop ' + field for field in fields.split())
        blocks.append(f'''proc {name} in owner:{kind} data?:word ok data err data
  locals {locals_}
  unpack owner {fields}
{drop}
  set data {code}
  return {tag}
end''')
    return '\n\n'.join(blocks) + '\n'
