"""Link two checked stdlib revisions into the same Rust iteration driver."""

ARMS = ('typed', 'raw', 'before', 'before_raw', 'rust')
FAMILIES = ('map', 'set')


def build(command, args, out, core, here):
    link = []
    dispatch = ['#include <stdbool.h>', '#include <stdint.h>']
    signature = '(uint64_t n, uint64_t mode, uint64_t passes, uint64_t raw, uint64_t *h)'
    for family in FAMILIES:
        symbol = 'vive_' + family
        for name, tree in [('before', args.before_core), ('after', core)]:
            folder = out/name
            folder.mkdir(exist_ok=True)
            src = tree/here.relative_to(core)/(family+'.vive')
            unit = folder/(family+'.c')
            obj = unit.with_suffix('.o')
            unit.write_text(command([args.native, 'export', src, 'perf_'+family, symbol]))
            command([args.cc,'-O3','-std=c11','-march=x86-64-v3','-I',tree/'runtime','-c',unit,'-o',obj])
            renamed = folder/(family+'-link.o')
            command(['objcopy','--redefine-sym',f'{symbol}={symbol}_{name}',obj,renamed])
            link.append('-Clink-arg='+str(renamed))
            dispatch.append(f'extern bool {symbol}_{name}{signature};')
        dispatch.extend([f'bool {symbol}{signature} {{',
                         f'    return (mode & 2 ? {symbol}_before : {symbol}_after)(n, mode & 1, passes, raw, h);', '}'])
    shim = out/'dispatch.c'
    shim.write_text('\n'.join(dispatch)+'\n')
    command([args.cc,'-O3','-std=c11','-march=x86-64-v3','-c',shim,'-o',shim.with_suffix('.o')])
    link.append('-Clink-arg='+str(shim.with_suffix('.o')))
    # The Rust executable links all three family symbols, even when only map/set are timed.
    deque = out/'deque.c'
    deque.write_text(command([args.native,'export',here/'deque.vive','perf_deque','vive_deque']))
    command([args.cc,'-O3','-std=c11','-march=x86-64-v3','-I',core/'runtime','-c',deque,'-o',deque.with_suffix('.o')])
    link.append('-Clink-arg='+str(deque.with_suffix('.o')))
    return link


def arguments(arm, mode):
    if arm in ('before','before_raw'):
        return ('typed' if arm=='before' else 'raw'), mode | 2
    return arm, mode


def ratios(out, cases, times, blocks):
    import csv
    import statistics

    pairs = [('typed','before'),('raw','before_raw'),('typed','rust'),('raw','rust'),('typed','raw')]
    with (out/'ratios.tsv').open('w') as f:
        writer = csv.writer(f,delimiter='\t')
        writer.writerow(['family','n','mode','passes','arm','control','median_ns','q25','median','q75'])
        for case in cases:
            for arm, control in pairs:
                actual = [times[case,arm,b] for b in range(blocks)]
                paired = [n/times[case,control,b] for b,n in enumerate(actual)]
                q25,median,q75 = statistics.quantiles(paired,n=4,method='inclusive')
                writer.writerow([*case,arm,control,statistics.median(actual),q25,median,q75])
