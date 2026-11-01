"""Authored provider/client/control families; never read expected observations."""
DOMAINS={'Seed':(0,1),'Mode':(0,1),'Corrupt':(0,3),
    'S0':(0,9),'S1':(10,19),'S2':(20,29),
    'E0':(30,39),'E1':(40,49),'E2':(50,59)}


def fields(family):
    good,bad=family['ok_fields'],family['err_fields']
    shared=family['layout']=='shared'
    yes=[('both' if shared and i<bad else 's')+str(i) for i in range(good)]
    no=[('both' if shared and i<good else 'e')+str(i) for i in range(bad)]
    order=['seed']
    for i in range(3):
        for group in (no,yes):
            if i<len(group) and group[i] not in order:order.append(group[i])
        if i==0:order.append('mode')
    order.append('corrupt')
    return yes,no,order


def source(family):
    alternatives=[]
    for name in family['order']:
        count=family['ok_fields' if name=='Ok' else 'err_fields']
        prefix='S' if name=='Ok' else 'E'
        alternatives.append(name+('('+','.join(prefix+str(i) for i in range(count))+')' if count else ''))
    return '\n'.join(['module word_arity_candidate;',
        *[f'domain {name}={low}..{high};' for name,(low,high) in DOMAINS.items()],
        'sum Answer { '+', '.join(alternatives)+' }',
        'deliver(mode:Mode,corrupt:Corrupt,seed:Seed)->Answer;',
        'pub run(seed:Seed,mode:Mode,corrupt:Corrupt)->Answer { return deliver(mode,corrupt,seed); }',
        'pub ignore(seed:Seed,mode:Mode,corrupt:Corrupt)->Seed { ignored:=deliver(mode,corrupt,seed); return seed; }',''])


def provider(family):
    yes,no,order=fields(family);inputs={'seed','mode','corrupt'}
    outputs=[n for n in order if n not in inputs]
    header='proc deliver in '+' '.join(n+('' if n in inputs else '?')+':word' for n in order)
    lines=['import storage',header+' ok '+(' '.join(yes) or '-')+' err '+(' '.join(no) or '-')]
    lines += ['  set '+n+' 999' for n in outputs]
    lines += ['  eq mode 0 -> refused selected']
    for label,active,prefix in [('selected',yes,'S'),('refused',no,'E')]:
        lines.append(label+':')
        for i,name in enumerate(active):
            low,high=DOMAINS[prefix+str(i)];stem=label+'_'+str(i)
            lines += [f'  eq corrupt {i+1} -> {stem}_invalid {stem}_seed',
                stem+'_invalid:',f'  set {name} {high+1}',f'  jump {stem}_join',
                stem+'_seed:',f'  eq seed 0 -> {stem}_low {stem}_high',
                stem+'_low:',f'  set {name} {low}',f'  jump {stem}_join',
                stem+'_high:',f'  set {name} {high}',stem+'_join:']
        lines += ['  drop '+n for n in outputs if n not in active]
        # Consume changed private inputs. Source caller words must survive.
        for name in ('seed','mode','corrupt'):lines += ['  set '+name+' 999','  drop '+name]
        lines += ['  return '+('ok' if label=='selected' else 'err')]
    return '\n'.join([*lines,'end',''])


def manual(family,import_path):
    """A separately authored direct-call wrapper, without Surface AST/emitter."""
    yes,no,order=fields(family);width=family['width']-1
    result=['tag',*('out'+str(i) for i in range(width))]
    outputs=[n for n in order if n not in ('seed','mode','corrupt')]
    formals=['seed:word','mode:word','corrupt:word',*(n+'?:word' for n in result)]
    locals_=['copy_seed:word','copy_mode:word','copy_corrupt:word','bound:word',*(n+'?:word' for n in outputs)]
    actuals=[('copy_'+n if n in ('seed','mode','corrupt') else n) for n in order]
    lines=['import '+import_path,'proc observe in '+' '.join(formals)+' ok = '+' '.join(result)+' err =',
        '  locals '+' '.join(locals_),'  le seed 1 ?','  le mode 1 ?','  le corrupt 3 ?',
        '  set copy_seed seed','  set copy_mode mode','  set copy_corrupt corrupt',
        '  call deliver '+' '.join(actuals)+' -> selected refused']
    for label,active,variant,prefix in [('selected',yes,'Ok','S'),('refused',no,'Err','E')]:
        lines.append(label+':')
        for i,name in enumerate(active):
            low,high=DOMAINS[prefix+str(i)]
            lines += [f'  set bound {low}',f'  le bound {name} ?',f'  le {name} {high} ?']
        lines += ['  set tag '+str(family['order'].index(variant))]
        lines += ['  set out'+str(i)+' '+(active[i] if i<len(active) else '0') for i in range(width)]
        lines += ['  drop '+name for name in active]
        lines += ['  return ok']
    return '\n'.join([*lines,'end',''])
