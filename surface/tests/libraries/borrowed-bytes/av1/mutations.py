"""Small deliberate edits to admitted Core, never production lowering."""
import re

from surface.tests.fixtures.provider_transfers import OutcomeTransfer


def mutate(text, kind):
    rows = text.splitlines()
    call = next(i for i, row in enumerate(rows) if row.strip().startswith('call av1_sized_obu_header '))
    transfer = OutcomeTransfer.locate(rows, call)
    fields = [rows[i].split()[1] for i in transfer.snapshots]
    tag = rows[transfer.tag].split()[1]
    if kind == 'span-and-payload-swapped':
        a, b = transfer.snapshots[:2]
        left, right = rows[a].split(), rows[b].split()
        rows[a] = f'  set {left[1]} {right[2]}'
        rows[b] = f'  set {right[1]} {left[2]}'
    elif kind == 'refusal-tagged-as-success':
        i = rows.index(f'  set {tag} 0', transfer.refusal, transfer.refusal_end)
        rows[i] = f'  set {tag} 1'
    elif kind == 'ignored-selected-field-guard-removed':
        i = next(i for i in range(transfer.success, transfer.refusal) if rows[i].startswith(f'  le {fields[2]} 15 else '))
        rows.pop(i)
    else:
        actual = rows[call].split()[2]
        inline = re.fullmatch(r'(\w+)\[(\w+),(\w+)\]', actual)
        if inline:
            # The frozen receipt passes the checked window at the call site.
            root, first, length = inline.groups()
        else:
            opening = next(i for i in range(call) if rows[i].startswith(f'  bytes.window {actual} '))
            root, first, length = rows[opening].split()[2:5]
        if kind == 'whole-parent-instead-of-window':
            rows[call] = rows[call].replace(f' {actual} ', f' {root} ', 1)
        elif kind == 'missing-inverted-bound':
            # An out-of-bounds call window takes the provider refusal edge.
            # Opening a descriptor explicitly gives that edge its own target.
            subtraction, = [row.split() for row in rows[:call] if row.startswith(f'  sub {length} ')]
            last = subtraction[2]
            i = next(i for i in range(call) if rows[i].startswith(f'  le {first} {last} else '))
            if not inline:
                rows[opening] = rows[opening].rsplit(' ', 1)[0] + ' _bad_window'
                # The call's refusal edge drops its live descriptor. A failed
                # open leaves this slot empty and enters the following transfer.
                release = rows.index(f'  drop {actual}', transfer.refusal, transfer.refusal_end)
                rows.insert(release + 1, '_bad_window:')
            rows.pop(i)
        else:
            assert kind == 'payload-containment-added'
            guard = next(row for row in rows[transfer.success:transfer.refusal] if row.startswith(f'  le {fields[2]} 15 else '))
            before = transfer.tag if inline else max(transfer.snapshots) + 1
            rows.insert(before, f'  le {fields[0]} {length} else {guard.split()[-1]}')
    return '\n'.join(rows) + '\n'
