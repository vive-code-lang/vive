"""Authored edge providers and manual wrappers; never read expected cases."""
MAXIMUM = 2**32 - 1


def domain(kind, index, variant):
    return 'Bool' if kind == 'B' else ('S' if variant == 'Ok' else 'E') + str(index)


def bounds(kind, index, variant):
    low = 0 if kind == 'B' else (0 if variant == 'Ok' else 30) + 10*index
    return low, 1 if kind == 'B' else low+9


def fields(family):
    good, bad = family['good'], family['bad']
    shared = family['layout'] == 'shared'
    yes = [('both' if shared and i < len(bad) else 's')+str(i) for i in range(len(good))]
    no = [('both' if shared and i < len(good) else 'e')+str(i) for i in range(len(bad))]
    inputs = ['raw', 'mode', 'which'] if family['kind'] == 'dynamic' else []
    order = []
    for i in range(3):
        if i < len(inputs):
            order.append(inputs[i])
        for group in (no, yes):
            if i < len(group) and group[i] not in order:
                order.append(group[i])
    return yes, no, inputs, order


def source(family):
    alternatives = []
    for variant in family['order']:
        kinds = family['good' if variant == 'Ok' else 'bad']
        payload = [domain(k, i, variant) for i, k in enumerate(kinds)]
        alternatives.append(variant + ('('+','.join(payload)+')' if payload else ''))
    dynamic = family['kind'] == 'dynamic'
    params = 'raw:Word,mode:Bool,which:Which' if dynamic else ''
    prototype = 'mode:Bool,which:Which,raw:Word' if dynamic else ''
    actuals = 'mode,which,raw' if dynamic else ''
    lines = ['module word_edge_candidate;', f'domain Word=0..{MAXIMUM};', 'domain Which=0..2;']
    for variant, prefix in [('Ok', 'S'), ('Err', 'E')]:
        for i in range(3):
            low, high = bounds('N', i, variant)
            lines.append(f'domain {prefix}{i}={low}..{high};')
    return '\n'.join([*lines, 'sum Answer { '+', '.join(alternatives)+' }',
        f'deliver({prototype})->Answer;', f'pub run({params})->Answer {{ return deliver({actuals}); }}',
        f'pub ignore({params})->Word {{ ignored:=deliver({actuals}); return '+('raw' if dynamic else '7')+'; }', ''])


def provider(family):
    yes, no, inputs, order = fields(family)
    outputs = [n for n in order if n not in inputs]
    header = 'proc deliver in '+(' '.join(n+('' if n in inputs else '?')+':word' for n in order) or '-')
    lines = ['import storage', header+' ok '+(' '.join(yes) or '-')+' err '+(' '.join(no) or '-')]
    lines += ['  set '+n+' 999' for n in outputs]
    dynamic = family['kind'] == 'dynamic'
    if dynamic:
        lines.append('  eq mode 0 -> refused selected')
    variants = [('selected', yes, 'Ok', family['good']), ('refused', no, 'Err', family['bad'])]
    for label, active, variant, kinds in variants:
        if not dynamic and variant != family['variant']:
            continue
        if dynamic:
            lines.append(label+':')
        for i, (name, kind) in enumerate(zip(active, kinds)):
            if not dynamic:
                lines.append(f'  set {name} {family["values"][i]}')
            else:
                stem = label+'_'+str(i)
                constant = i % 2 if kind == 'B' else bounds(kind, i, variant)[0]
                lines += [f'  eq which {i} -> {stem}_raw {stem}_constant', stem+'_raw:',
                    f'  set {name} raw', f'  jump {stem}_join', stem+'_constant:',
                    f'  set {name} {constant}', stem+'_join:']
        lines += ['  drop '+name for name in outputs if name not in active]
        for name in inputs:
            lines += ['  set '+name+' 999', '  drop '+name]
        lines.append('  return '+('ok' if variant == 'Ok' else 'err'))
    return '\n'.join([*lines, 'end', ''])


def manual(family, import_path):
    """Explicit guards/copies/tags, without Surface parsing or emission."""
    yes, no, inputs, order = fields(family)
    outputs = [n for n in order if n not in inputs]
    results = ['tag', *('out'+str(i) for i in range(family['width']-1))]
    formals = [*(n+':word' for n in inputs), *(n+'?:word' for n in results)]
    locals_ = ['bound:word', *('copy_'+n+':word' for n in inputs), *(n+'?:word' for n in outputs)]
    lines = ['import '+import_path, 'proc observe in '+' '.join(formals)+' ok = '+' '.join(results)+' err =',
             '  locals '+' '.join(locals_)]
    if inputs:
        lines += ['  le mode 1 ?', '  le which 2 ?', *('  set copy_'+n+' '+n for n in inputs)]
    actuals = ['copy_'+n if n in inputs else n for n in order]
    lines.append('  call deliver '+' '.join(actuals)+' -> selected refused')
    for label, active, variant, kinds in [('selected', yes, 'Ok', family['good']), ('refused', no, 'Err', family['bad'])]:
        lines.append(label+':')
        for i, (name, kind) in enumerate(zip(active, kinds)):
            low, high = bounds(kind, i, variant)
            if low:
                lines += [f'  set bound {low}', f'  le bound {name} ?']
            lines.append(f'  le {name} {high} ?')
        lines.append('  set tag '+str(family['order'].index(variant)))
        lines += ['  set out'+str(i)+' '+(active[i] if i < len(active) else '0') for i in range(family['width']-1)]
        lines += ['  drop '+name for name in active]
        lines.append('  return ok')
    return '\n'.join([*lines, 'end', ''])
