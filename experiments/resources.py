"""Finite acyclic resource CFG feasibility checker. It does not check language source."""
from copy import deepcopy


def check(program):
    diagnostics, traces = [], []
    blocks = program['blocks']

    def error(code, message, block, operation):
        diagnostics.append(dict(code=code, message=message, block=block, operation=operation))

    def walk(label, bindings, owners, tasks, stack, trace):
        if label in stack:
            error('R009', 'Cycles are unsupported by this feasibility checker', label, 0); return
        if label not in blocks:
            error('R010', 'Unknown branch target', label, 0); return
        bindings, owners, tasks, trace = deepcopy((bindings, owners, tasks, trace))
        block = blocks[label]
        failed = False

        def lookup(name, index):
            token = bindings.get(name)
            if token is None or token not in owners:
                error('R002', f'{name}: owner was consumed or never acquired', label, index)
                return None
            return token

        for index, op in enumerate(block.get('ops', [])):
            action = op['op']; name = op.get('name', '')
            if action == 'acquire':
                if name in bindings:
                    error('R004', 'Binding already exists', label, index); failed = True; break
                token = label + ':' + str(index)
                parent = None
                if op.get('parent'):
                    parent = lookup(op['parent'], index)
                    if parent is None: failed = True; break
                    if owners[parent]['state'] != 'authenticated':
                        error('R003', 'Channel requires an authenticated session', label, index); failed = True; break
                owners[token] = dict(state='channel' if parent else 'connected', registered=op.get('using', False), parent=parent)
                bindings[name] = token; trace.append('acquire:' + name)
            elif action == 'copy':
                error('R004', 'Resource cannot be copied', label, index); failed = True; break
            elif action in ('auth', 'use', 'move', 'close', 'export', 'spawn'):
                token = lookup(name, index)
                if token is None: failed = True; break
                owner = owners[token]
                if action == 'auth':
                    if owner['state'] != 'connected':
                        error('R003', 'Authentication requires connected state', label, index); failed = True; break
                    owner['state'] = 'authenticated'
                elif action == 'use':
                    if owner['state'] not in ('authenticated', 'channel'):
                        error('R003', 'Session is not authenticated', label, index); failed = True; break
                elif action == 'move':
                    destination = op['to']
                    if destination in bindings:
                        error('R004', 'Transfer destination already exists', label, index); failed = True; break
                    bindings[name] = None; bindings[destination] = token
                elif action in ('close', 'export', 'spawn'):
                    if any(value['parent'] == token for value in owners.values()) or any(task['parent'] == token for task in tasks):
                        error('R005', 'Dependent channel remains live', label, index); failed = True; break
                    if action == 'export' and not program.get('returns_resource', False):
                        error('R008', 'Exported resource is not declared', label, index); failed = True; break
                    if action == 'export' and owner['parent'] is not None:
                        error('R006', 'Channel export would escape its parent owner', label, index); failed = True; break
                    if action == 'spawn':
                        if op.get('borrowed', False):
                            error('R006', 'Borrowed resource escapes owner scope', label, index); failed = True; break
                        if not op.get('child_finalizes', False):
                            error('R007', 'Child has no checked finalization summary', label, index); failed = True; break
                        if any(task['name'] == op['task'] for task in tasks):
                            error('R010', 'Task name already exists', label, index); failed = True; break
                        tasks.append(dict(name=op['task'], parent=owner['parent']))
                    del owners[token]; bindings[name] = None
                trace.append(action + ':' + name)
            elif action == 'join':
                task = next((task for task in tasks if task['name'] == op['task']), None)
                if task is None:
                    error('R010', 'Unknown or already joined task', label, index); failed = True; break
                tasks.remove(task); trace.append('join:' + op['task'])
            else:
                error('R010', 'Unknown resource operation', label, index); failed = True; break
        if failed: return
        terminal = block.get('next', 'return')
        if isinstance(terminal, list):
            if len(terminal) != 2:
                error('R010', 'Conditional requires exactly two targets', label, len(block.get('ops', []))); return
            for target in terminal:
                walk(target, bindings, owners, tasks, stack + [label], trace)
        elif terminal not in ('return', 'error'):
            walk(terminal, bindings, owners, tasks, stack + [label], trace)
        else:
            for task in tasks:
                trace.append('scope-join:' + task['name'])
            # Reverse acquisition is also dependency order for this restricted model.
            for token, value in reversed(list(owners.items())):
                if not value['registered']:
                    error('R001', 'Cleanup obligation remains on ' + terminal, label, len(block.get('ops', [])))
                else:
                    trace.append('cleanup:' + token)
            traces.append(dict(exit=terminal, block=label, events=trace))

    walk(program.get('entry', 'entry'), {}, {}, [], [], [])
    unique = {(d['block'], d['operation'], d['code'], d['message']): d for d in diagnostics}
    return dict(ok=not unique, diagnostics=[unique[k] for k in sorted(unique)], paths=traces,
                scope='acyclic explicit resource IR; task finalization summaries are trusted inputs')


def fixtures():
    def program(ops, **kwargs):
        return dict(blocks={'entry': dict(ops=ops)}, **kwargs)

    acquire = dict(op='acquire', name='s', using=True)
    auth = dict(op='auth', name='s')
    cases = [
        ('normal-scope', program([acquire, auth, dict(op='use', name='s')]), None),
        ('raw-leak', program([dict(op='acquire', name='s')]), 'R001'),
        ('use-after-close', program([acquire, dict(op='close', name='s'), dict(op='use', name='s')]), 'R002'),
        ('unauthenticated', program([acquire, dict(op='use', name='s')]), 'R003'),
        ('duplicate', program([acquire, dict(op='copy', name='s')]), 'R004'),
        ('move-use-old', program([acquire, dict(op='move', name='s', to='next'), dict(op='use', name='s')]), 'R002'),
        ('move-valid', program([acquire, auth, dict(op='move', name='s', to='next'), dict(op='use', name='next')]), None),
        ('channel-parent-order', program([acquire, auth, dict(op='acquire', name='c', using=True, parent='s'), dict(op='close', name='s')]), 'R005'),
        ('channel-scope', program([acquire, auth, dict(op='acquire', name='c', using=True, parent='s'), dict(op='use', name='c')]), None),
        ('channel-export-escape', program([acquire, auth, dict(op='acquire', name='c', using=True, parent='s'), dict(op='export', name='c')], returns_resource=True), 'R006'),
        ('channel-task-parent-close', program([acquire, auth, dict(op='acquire', name='c', using=True, parent='s'), dict(op='spawn', name='c', task='t', child_finalizes=True), dict(op='close', name='s')]), 'R005'),
        ('channel-task-joined-close', program([acquire, auth, dict(op='acquire', name='c', using=True, parent='s'), dict(op='spawn', name='c', task='t', child_finalizes=True), dict(op='join', task='t'), dict(op='close', name='s')]), None),
        ('borrowed-escape', program([acquire, dict(op='spawn', name='s', task='t', borrowed=True, child_finalizes=True)]), 'R006'),
        ('uncontracted-child', program([acquire, dict(op='spawn', name='s', task='t')]), 'R007'),
        ('owned-task', program([acquire, auth, dict(op='spawn', name='s', task='t', child_finalizes=True), dict(op='join', task='t')]), None),
        ('undeclared-export', program([acquire, dict(op='export', name='s')]), 'R008'),
        ('declared-export', program([acquire, dict(op='export', name='s')], returns_resource=True), None),
        ('both-exits-clean', dict(blocks={'entry': dict(ops=[acquire], next=['yes', 'no']), 'yes': dict(ops=[], next='return'), 'no': dict(ops=[], next='error')}), None),
        ('one-path-leaks', dict(blocks={'entry': dict(ops=[dict(op='acquire', name='s')], next=['yes', 'no']), 'yes': dict(ops=[dict(op='close', name='s')]), 'no': dict(ops=[], next='error')}), 'R001'),
        ('cycle-explicitly-unsupported', dict(blocks={'entry': dict(ops=[], next='entry')}), 'R009'),
    ]
    return cases
