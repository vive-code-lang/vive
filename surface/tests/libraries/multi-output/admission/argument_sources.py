"""Dimension-only argument fixtures; no expected-case or compiler reads."""


def fields(family):
    inputs = ['n'+str(i) for i in range(family['arity'])]
    reversed_inputs = inputs[::-1]
    middle = len(inputs)//2
    order = ['s0', *reversed_inputs[:middle], 'e0', *reversed_inputs[middle:], 's1', 's2']
    return inputs, order


def source(family):
    inputs, _ = fields(family)
    params = ','.join(name+':N' for name in inputs)
    prototype = ','.join(name+':N' for name in inputs[::-1])
    actuals = ','.join(inputs[::-1])
    alternatives = ', '.join(name+('(Total,N,N)' if name == 'Ok' else '(Total)') for name in family['order'])
    alias_param = 'seed:N' if inputs else ''
    alias_actuals = ','.join('seed' for _ in inputs)
    return '\n'.join(['module word_argument_candidate;', 'domain N=0..9;', 'domain Total=0..20000;',
        'sum Answer { '+alternatives+' }', f'deliver({prototype})->Answer;',
        f'pub run({params})->Answer {{ return deliver({actuals}); }}',
        f'pub ignore({params})->N {{ ignored:=deliver({actuals}); return '+(inputs[0] if inputs else '7')+'; }',
        f'pub alias({alias_param})->Answer {{ return deliver({alias_actuals}); }}', ''])


def provider(family):
    inputs, order = fields(family)
    header = 'proc deliver in '+' '.join(n+('' if n in inputs else '?')+':word' for n in order)
    lines = ['import storage', header+' ok s0 s1 s2 err e0',
        '  locals total:word scratch:word first:word last:word',
        '  set total 0', '  set first '+(inputs[0] if inputs else '0'),
        '  set last '+(inputs[-1] if inputs else '0')]
    lines += ['  set '+n+' 999' for n in ('s0', 's1', 's2', 'e0')]
    for index, name in enumerate(inputs):
        lines += [f'  mul scratch {name} {index+1}', '  add total total scratch',
                  f'  set {name} 999', f'  drop {name}']
    if inputs:
        lines.append('  eq first 0 -> refused selected')
    else:
        lines.append('  jump '+('selected' if family['constant_exit'] == 'Ok' else 'refused'))
    lines += ['selected:', '  set s0 total', '  set s1 first', '  set s2 last', '  drop e0', '  return ok',
              'refused:', '  set e0 total', '  drop s0', '  drop s1', '  drop s2', '  return err', 'end', '']
    return '\n'.join(lines)


def manual(family, import_path):
    inputs, order = fields(family)
    results = ['tag', 'total', 'first', 'last']
    formals = [*(n+':word' for n in inputs), *(n+'?:word' for n in results)]
    locals_ = [*('copy_'+n+':word' for n in inputs), *(n+'?:word' for n in ('s0', 'e0', 's1', 's2'))]
    lines = ['import '+import_path, 'proc observe in '+' '.join(formals)+' ok = '+' '.join(results)+' err =',
             '  locals '+' '.join(locals_)]
    for name in inputs:
        lines += ['  le '+name+' 9 ?', '  set copy_'+name+' '+name]
    actuals = ['copy_'+n if n in inputs else n for n in order]
    lines += ['  call deliver '+' '.join(actuals)+' -> selected refused', 'selected:',
        '  le s0 20000 ?', '  le s1 9 ?', '  le s2 9 ?', '  set tag '+str(family['order'].index('Ok')),
        '  set total s0', '  set first s1', '  set last s2', '  drop s0', '  drop s1', '  drop s2', '  return ok',
        'refused:', '  le e0 20000 ?', '  set tag '+str(family['order'].index('Err')),
        '  set total e0', '  set first 0', '  set last 0', '  drop e0', '  return ok', 'end', '']
    return '\n'.join(lines)
