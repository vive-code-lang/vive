"""Finite read-contract model, independent of the literal answer corpus.

This deliberately models declared comparison policies, not current Vive typing.
No compiler or expected-result data is imported. Addresses are logical places;
even deliberately broken lifetime checks never dereference native storage.
"""

POLICIES = {'snapshot', 'place', 'stable-shallow'}
MUTATIONS = {
    'snapshot-tracks-place', 'snapshot-deep-clones', 'stable-starts-at-call',
    'stable-freezes-pointees', 'stable-freezes-unrelated', 'stable-ends-too-late',
    'allow-expired-loan', 'reject-all-result-loans', 'forget-identity',
    'ignore-link-field-freeze', 'allow-global-retention',
    'result-loan-follows-link', 'allow-same-value-write',
}
FIELDS = {'word', 'link', 'cell-A', 'cell-B', 'unrelated'}
STAGES = {'before': 'before', 'arguments': 'later-argument',
          'callee': 'callback', 'after': 'after'}


def validate(program, initial):
    """Malformed fixtures are tool errors, never language rejections."""
    if not isinstance(initial, dict) or set(initial) != FIELDS:
        raise ValueError('invalid initial fields')
    if initial['link'] not in ('cell-A', 'cell-B') or any(
            type(initial[k]) is not int for k in FIELDS - {'link'}):
        raise ValueError('invalid initial value')
    if not isinstance(program, list): raise ValueError('program must be a list')
    phase, scratch, result = 'before', False, False
    for instruction in program:
        if not isinstance(instruction, list) or not instruction:
            raise ValueError('invalid instruction')
        op, *args = instruction
        if op == 'bind' and not args and phase == 'before': phase = 'arguments'
        elif op == 'call' and not args and phase == 'arguments': phase = 'callee'
        elif op == 'return' and not args and phase == 'callee': phase = 'after'
        elif op == 'write' and len(args) == 3:
            stage, target, value = args
            if stage != STAGES[phase] or target not in FIELDS:
                raise ValueError('invalid writer stage or target')
            if (target == 'link' and value not in ('cell-A', 'cell-B')) or (
                    target != 'link' and type(value) is not int):
                raise ValueError('invalid write value')
        elif op == 'read' and phase == 'callee' and args in (['inline'], ['pointee']): pass
        elif op == 'same-place' and phase == 'callee' and not args: pass
        elif op == 'scratch' and phase == 'callee' and not args: scratch = True
        elif op == 'escape' and phase == 'callee' and len(args) == 2:
            target, destination = args
            if target not in ('param', 'pointee', 'scratch') or destination not in ('result', 'global'):
                raise ValueError('invalid capture target or destination')
            if target == 'scratch' and not scratch: raise ValueError('scratch not materialized')
            if result: raise ValueError('multiple result loans')
            result = destination == 'result'
        elif op == 'read-loan' and phase == 'after' and not args and result: pass
        else: raise ValueError('invalid instruction or phase: '+str(instruction))
    if phase != 'after': raise ValueError('missing complete call')


def refusal(program, policy, mutation, initial):
    phase = 'before'
    shadow = dict(initial)
    for op, *args in program:
        if op == 'bind': phase = 'arguments'
        elif op == 'call': phase = 'callee'
        elif op == 'return': phase = 'after'
        elif op == 'write':
            _, target, value = args
            active = phase in ('arguments', 'callee')
            if mutation == 'stable-starts-at-call': active = phase == 'callee'
            if mutation == 'stable-ends-too-late': active = phase != 'before'
            footprint = {'word', 'link'}
            if mutation == 'ignore-link-field-freeze': footprint.remove('link')
            if mutation == 'stable-freezes-pointees': footprint |= {'cell-A', 'cell-B'}
            if mutation == 'stable-freezes-unrelated': footprint.add('unrelated')
            if mutation == 'allow-same-value-write' and value == shadow[target]: active = False
            if policy == 'stable-shallow' and active and target in footprint:
                return 'write-during-stability'
            shadow[target] = value
        elif op == 'escape':
            target, destination = args
            if destination == 'global' and mutation != 'allow-global-retention':
                return 'loan-outlives-origin'
            if destination == 'result':
                if mutation == 'reject-all-result-loans': return 'loan-outlives-origin'
                if (target == 'scratch' or (target == 'param' and policy == 'snapshot')) and mutation != 'allow-expired-loan':
                    return 'loan-outlives-origin'
    return None


def execute(program, policy, initial, mutation=None):
    if policy not in POLICIES: raise ValueError('unknown policy')
    if mutation is not None and mutation not in MUTATIONS: raise ValueError('unknown mutation')
    validate(program, initial)
    state = dict(initial)
    reason = refusal(program, policy, mutation, initial)
    if reason:
        return dict(accepted=False, reason=reason, observations=[], writes=[], state=state)
    observations, writes = [], []
    param = scratch = loan = cloned_cells = None
    for op, *args in program:
        if op == 'bind':
            param = ({k: state[k] for k in ('word', 'link')}
                     if policy == 'snapshot' and mutation != 'snapshot-tracks-place' else state)
            if policy == 'snapshot' and mutation == 'snapshot-deep-clones':
                cloned_cells = {k: state[k] for k in ('cell-A', 'cell-B')}
        elif op == 'read':
            value = param['word'] if args[0] == 'inline' else (
                cloned_cells if cloned_cells is not None else state)[param['link']]
            observations.append(['read:'+args[0], value])
        elif op == 'write':
            _, target, value = args
            state[target] = value; writes.append([target, value])
        elif op == 'same-place':
            observations.append([op, True if mutation == 'forget-identity' else param is state])
        elif op == 'scratch':
            scratch = {'word': param['word']}; observations.append([op, scratch['word']])
        elif op == 'escape' and args[1] == 'result':
            loan = ((param, 'word') if args[0] == 'param' else
                    (scratch, 'word') if args[0] == 'scratch' else (state, param['link']))
            if args[0] == 'pointee' and mutation == 'result-loan-follows-link':
                loan = (state, 'follow-link')
        elif op == 'read-loan':
            key = state['link'] if loan[1] == 'follow-link' else loan[1]
            observations.append([op, loan[0][key]])
    return dict(accepted=True, reason=None, observations=observations, writes=writes, state=state)
