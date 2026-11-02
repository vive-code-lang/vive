"""Count complete compiler instructions and the named pass/checker entries."""
from benchmarks.studies.core.compiler_clock import measure
from benchmarks.studies.core.compiler_exports.replay import observe_ir


def read(path, role):
    prefix = 'l_Vive_Core_' if role in ('after','slot-mask') else 'l_Vive_Values_'
    targets = {
        'checked_flow': prefix+'Check_flow',
        'resolve_line': prefix+'Check_resolveLine',
        'range_select': prefix+'Range_select',
    }
    if role in ('after','slot-mask'):
        targets.update(source_parse='l_Vive_Source_parse', compiler_load='l_Vive_Compiler_load',
                       access_bounds='l_Vive_Core_Optimizer_accessBounds')
        suffix = '6' if role == 'slot-mask' else '5'
        targets['occupied_slot_map'] = 'l_Array_mapMUnsafe_map___at_Vive_Core_Check_flow___spec__'+suffix
    else:
        targets.update(source_parse='l_Vive_Values_parseForCheck')
    predicates = {name: (lambda caller, callee, target=target: callee == target and caller != callee)
                  for name,target in targets.items()}
    return {'targets':targets, **observe_ir(path,predicates=predicates)}


def collect(args, cores, sources, config, roles, cpu, out):
    names = args.case or (list(config['compiler']) if args.full or args.all_cases else ['byte_compare'])
    names = ['startup', *(name for name in names if name != 'startup')]
    rows = []
    for name in names:
        for role in roles:
            command = [cores[role]/'.lake/build/bin/nativeC']
            if name != 'startup':
                item = config['compiler'][name]
                command.extend([*item['prefix'],sources[role]/item['path'],*item['suffix']])
            profile = out/(role+'-'+name+'.out')
            run = measure(['valgrind','--quiet','--tool=callgrind','--cache-sim=no','--branch-sim=no',
                           '--callgrind-out-file='+str(profile),*command], cpu=cpu,cwd=cores[role])
            if run['exit'] != (2 if name == 'startup' else 0):
                raise ValueError((role,name,run['exit'],run['stderr']))
            rows.append(dict(case=name, role=role, compiler_exit=run['exit'], **read(profile,role)))
    return rows
