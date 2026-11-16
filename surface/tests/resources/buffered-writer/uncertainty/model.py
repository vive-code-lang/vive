"""Scripted checked values/custody; no file, syscall or native event observer.

Only authored provider action stimuli enter this builder. Expected reports and
scores are never read. Unknown tracking is intentionally not a replayable suffix.
"""


def outcome(value):
    if type(value) is not dict or len(value) != 1:
        raise ValueError('one explicit terminal outcome required')
    tag, code = next(iter(value.items()))
    if tag not in ('ok', 'err') or type(code) is not int or not 0 <= code <= 63:
        raise ValueError('terminal requires an exact Code')
    if tag == 'ok' and code != 0:
        raise ValueError('success data must be zero')
    return tag, code


def source(actions, *, core_refusal=False, invalid_payload=False):
    if type(actions) is not dict or 'flush_outcome' not in actions:
        raise ValueError('explicit flush action required')
    flush = actions['flush_outcome']
    arm, prefix = flush['arm'], flush['write_prefix']
    if arm not in ('Cleaned', 'DirtyLeft', 'NoReceipt') or type(prefix) is not int or prefix not in (0, 1, 2):
        raise ValueError('explicit known arm and bounded progress required')
    if arm == 'Cleaned' and prefix != 2 or arm == 'DirtyLeft' and prefix != 1:
        raise ValueError('selected arm must agree with the scripted progress policy')
    code = flush.get('code', 0)
    if type(code) is not int or not 0 <= code <= 63:
        raise ValueError('ordinary outcome requires an exact Code')
    if invalid_payload:
        if arm != 'NoReceipt':
            raise ValueError('the malformed payload control targets Uncertain')
        code = 64
    blocks = ['''resource Clean handle:word
resource Dirty handle:word head:word tail:word remaining:word
resource Uncertain handle:word first:word second:word private_progress:word
sealed variant WriteState = Cleaned clean:Clean | DirtyLeft dirty:Dirty code:word | NoReceipt uncertain:Uncertain code:word

proc open_writer in owner?:Clean data?:word ok owner data err data
  locals handle:word
  set handle 17
  set data 0
  pack owner handle
  return ok
end

proc queue in owner:Clean a:word b:word next?:Dirty data?:word ok a b next err owner a b data
  locals handle:word head:word tail:word remaining:word
  unpack owner handle
  add head a 0
  add tail b 0
  set remaining 2
  pack next handle head tail remaining
  return ok
end''']
    if core_refusal:
        body = '''call discard_dirty owner final -> settled settled
settled:
  drop final
  return err'''
    elif arm == 'Cleaned':
        body = '''unpack owner handle head tail remaining
  drop head
  drop tail
  drop remaining
  pack clean handle
  inject state Cleaned clean
  return ok'''
    elif arm == 'DirtyLeft':
        body = f'''unpack owner handle head tail remaining
  drop head
  move tail head
  set tail 0
  set remaining 1
  set payload {code}
  pack dirty handle head tail remaining
  inject state DirtyLeft dirty payload
  return ok'''
    else:
        body = f'''unpack owner handle head tail remaining
  drop remaining
  set progress {prefix}
  set payload {code}
  pack uncertain handle head tail progress
  inject state NoReceipt uncertain payload
  return ok'''
    blocks.append(f'''proc flush_outcome in owner:Dirty state?:WriteState ok state err -
  locals handle:word head:word tail:word remaining:word progress:word payload:word final:word clean:Clean dirty:Dirty uncertain:Uncertain
  {body}
end''')
    retry = actions.get('retry', {'write_remaining': False, 'err': 63})
    if type(retry.get('write_remaining')) is not bool:
        raise ValueError('retry needs explicit suffix behavior')
    retry_tag, retry_code = outcome({k: v for k, v in retry.items() if k in ('ok', 'err')})
    if retry_tag == 'ok' and not retry['write_remaining']:
        raise ValueError('successful retry must settle the known suffix')
    retry_body = ('''drop head
  drop tail
  drop remaining
  pack next handle
  return ok''' if retry_tag == 'ok' else
                  f'''set data {retry_code}
  pack owner handle head tail remaining
  return err''')
    blocks.append(f'''proc retry_known in owner:Dirty next?:Clean data?:word ok next err owner data
  locals handle:word head:word tail:word remaining:word
  unpack owner handle head tail remaining
  {retry_body}
end''')
    resolve = actions.get('resolve', {'confirmed_complete': False, 'err': 63})
    if type(resolve.get('confirmed_complete')) is not bool:
        raise ValueError('resolve needs an explicit receipt policy')
    resolve_tag, resolve_code = outcome({k: v for k, v in resolve.items() if k in ('ok', 'err')})
    if resolve_tag == 'ok' and not resolve['confirmed_complete']:
        raise ValueError('successful resolve needs an authoritative complete receipt')
    resolve_body = ('''drop first
  drop second
  drop progress
  pack next handle
  return ok''' if resolve_tag == 'ok' else
                    f'''set data {resolve_code}
  pack owner handle first second progress
  return err''')
    blocks.append(f'''proc resolve in owner:Uncertain next?:Clean data?:word ok next err owner data
  locals handle:word first:word second:word progress:word
  unpack owner handle first second progress
  {resolve_body}
end''')
    for name, kind, fields, control in (
            ('close_clean', 'Clean', ('handle',), 'close'),
            ('discard_dirty', 'Dirty', ('handle', 'head', 'tail', 'remaining'), 'discard'),
            ('release_unknown', 'Uncertain', ('handle', 'first', 'second', 'progress'), 'release')):
        tag, code = outcome(actions.get(control, {'ok': 0}))
        declarations = ' '.join(field + ':word' for field in fields)
        drops = '\n'.join('  drop ' + field for field in fields)
        blocks.append(f'''proc {name} in owner:{kind} data?:word ok data err data
  locals {declarations}
  unpack owner {' '.join(fields)}
{drops}
  set data {code}
  return {tag}
end''')
    return '\n\n'.join(blocks) + '\n'
