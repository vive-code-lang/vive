"""Two private Core frames for one immutable Words root; no Source admission policy."""
from .model import fail


def render(dispatch_name, frame_name, left_worker, right_worker,
           left_flat_kinds, right_flat_kinds, left_width, right_width, token):
    """Return dispatcher then outer-frame Core lines, including end separators.

    Root owns names, worker purity, pooling, two-helper budget and source maps.
    The outer argument order is root, left words, right words, status, left
    outputs, right outputs. All output arguments are initially vacant words.
    """
    left_kinds, right_kinds = tuple(left_flat_kinds), tuple(right_flat_kinds)
    for kinds in (left_kinds, right_kinds):
        if kinds.count('span') != 1 or any(kind not in ('span', 'word') for kind in kinds):
            fail('S_VIEW', 'task span frames require one span per arm and copyable word captures', token)
    if any(type(width) is not int or width < 1 for width in (left_width, right_width)):
        fail('S_LIMIT', 'task span frames require positive word result widths', token)
    left_count, right_count = len(left_kinds)-1, len(right_kinds)-1
    output_count = 1 + left_width + right_width
    # Core elaboration adds one shared literal-zero slot for both span.open
    # operations. Count it in addition to count/left_child/right_child locals.
    outer_slots = 1 + left_count + right_count + output_count + 3 + 1
    inner_slots = 2 + left_count + right_count + output_count
    if max(outer_slots, inner_slots) > 256:
        fail('S_LIMIT', 'task span frame slot budget exceeds 256', token)
    left_words = [f'l{i}' for i in range(left_count)]
    right_words = [f'r{i}' for i in range(right_count)]
    left_outputs = [f'left_value{i}' for i in range(left_width)]
    right_outputs = [f'right_value{i}' for i in range(right_width)]
    words = left_words + right_words
    outputs = ['status', *left_outputs, *right_outputs]
    vacant = [f'{name}?:word' for name in outputs]
    inner_inputs = ['left:span', 'right:span', *[f'{name}:word' for name in words]]
    outer_inputs = ['root:span', *[f'{name}:word' for name in words]]
    publication = ' '.join(outputs)

    def actuals(kinds, span, captures):
        positions = iter(captures)
        return [span if kind == 'span' else next(positions) for kind in kinds]

    left_actuals = actuals(left_kinds, 'left', left_words) + left_outputs
    right_actuals = actuals(right_kinds, 'right', right_words) + right_outputs
    lines = [f'private proc {dispatch_name} in {" ".join(inner_inputs+vacant)} ok = {publication} err =',
             f'  parallel {left_worker} {" ".join(left_actuals)} | '
             f'{right_worker} {" ".join(right_actuals)} -> both left_only right_only neither unstarted']
    for label, status, unavailable in (
            ('both', 0, []), ('left_only', 1, right_outputs),
            ('right_only', 2, left_outputs), ('neither', 3, left_outputs+right_outputs),
            ('unstarted', 4, left_outputs+right_outputs)):
        lines.append(label+':')
        lines.extend(f'  set {name} 0' for name in unavailable)
        lines.extend((f'  set status {status}', '  return ok'))
    lines.extend(('end', ''))
    call = ' '.join(['left_child', 'right_child', *words, *outputs])
    lines.extend((f'private proc {frame_name} in {" ".join(outer_inputs+vacant)} ok = {publication} err =',
                  '  locals count?:word left_child?:span right_child?:span',
                  '  span.len count root',
                  '  span.open left_child root 0 count else unopened',
                  '  span.open right_child root 0 count else only_left',
                  f'  call {dispatch_name} {call} -> selected trapped',
                  'selected:', '  drop right_child', '  drop left_child', '  return ok',
                  'trapped:', '  drop right_child', '  drop left_child', '  return err',
                  'only_left:', '  drop left_child',
                  'unopened:', '  return err', 'end', ''))
    return lines
