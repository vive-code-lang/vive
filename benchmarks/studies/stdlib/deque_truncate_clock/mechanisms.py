"""Compare dense word fill and bulk clear at the same checked lifecycle ABI."""
import json
from pathlib import Path
import subprocess

from benchmarks.studies.stdlib.deque_transfer_clock.clock import grade
from benchmarks.studies.stdlib.deque_transfer_clock.wrap_products import LAYOUTS, link_driver
from prepare import CFLAGS, cpp, issued

CLEAR = """static inline bool vv_p_9(vv_type_2 *restrict a0) {
"""
CLEAR_FULL = """  if (a0->f0.len && a0->f0.len == a0->f0.cap) {
    memset(a0->f0.used, 0, a0->f0.cap);
    a0->f0.len = 0;
    a0->f1 = 0;
    return true;
  }
"""
FILL = """static inline bool vv_p_3(vv_type_2 *restrict a0, uint64_t a1, uint64_t a2, uint64_t a3) {
"""
FILL_FULL = """  if (a1 && a1 == a0->f0.cap && a0->f0.len == 0 && a0->f1 == 0 &&
      a3 <= a1 && (a1 & (a1 - 1)) == 0) {
    uint64_t *items = a0->f0.data;
    for (uint64_t i = 0; i < a3; ++i)
      items[a1 - 1 - i] = (a2 + i) * UINT64_C(2654435761) + 97;
    for (uint64_t i = a3; i < a1; ++i)
      items[i - a3] = (a2 + i) * UINT64_C(2654435761) + 97;
    memset(a0->f0.used, 1, a1);
    a0->f0.len = a1;
    a0->f1 = (a1 - a3) & (a1 - 1);
    return true;
  }
"""
ARMS = ('ordinary', 'clear', 'fill', 'both')


def prepare(args, out):
    frozen = issued(args, 'selected', 'after')
    kind, symbol = 'suffix_word', 'vive_suffix_word'
    original = (frozen / (kind + '.c')).read_text()
    if original.count(CLEAR) != 1 or original.count(FILL) != 1:
        raise ValueError('the frozen word export lacks its measured clear or fill function')
    for layout in LAYOUTS:
        (out / f'{kind}-ordinary-{layout}').symlink_to(frozen / f'{kind}-vive-{layout}')
    for arm in ARMS[1:]:
        body = original
        if arm in ('clear','both'):
            body = body.replace(CLEAR, CLEAR + CLEAR_FULL)
        if arm in ('fill','both'):
            body = body.replace(FILL, FILL + FILL_FULL)
        unit, obj = out / (arm + '.c'), out / (arm + '.o')
        unit.write_text(body)
        project = frozen / 'project/core'
        subprocess.run([args.cc,*CFLAGS,'-DVIVE_OBSERVE=0','-I',project/'runtime','-c',unit,'-o',obj],check=True)
        link_driver(args.cc,CFLAGS,project/'bench/owned-vector/driver.c',out,kind,arm,symbol,obj)


def instructions(args, out, geometries, digest):
    profiles = out / 'profiles'
    profiles.mkdir()
    cpp_dir = cpp(args,'selected')
    rust_dir = issued(args,'selected')
    jobs = {arm:(out/f'suffix_word-{arm}-clock-first','vive_suffix_word') for arm in ARMS}
    jobs.update(cpp=(cpp_dir/'suffix_word-cpp-clock-first','run_suffix_word'),
                rust=(rust_dir/'suffix_word-rust-clock-first','run_suffix_word'))
    rows=[]
    for arm,(exe,symbol) in jobs.items():
        for kind,n,mode in geometries:
            trace = profiles / f'{arm}-{n}-{mode}.callgrind'
            argv = ['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect='+symbol,
                    '--callgrind-out-file='+str(trace),str(exe),str(n),str(mode),'1']
            proc = subprocess.run(argv,text=True,capture_output=True,check=True)
            if int(proc.stdout.split()[0]) != digest(kind,n,mode):
                raise ValueError(f'{arm} {n} {mode} returned the wrong complete result')
            ir = int(next(line.split()[1] for line in trace.read_text().splitlines() if line.startswith('summary:')))
            if ir <= 0:
                raise ValueError(f'empty instruction region in {trace}')
            rows.append({'arm':arm,'n':n,'mode':mode,'symbol':symbol,'Ir':ir,'digest':int(proc.stdout.split()[0])})
            (trace.with_suffix('.stderr')).write_text(proc.stderr)
    return rows


def run(args,out,operator,digest):
    from replay import complete_results, selections
    prepare(args,out)
    checked=complete_results(out,ARMS,digest,('suffix_word',))
    geometries=[('suffix_word',n,mode) for n in (4096,65536) for mode in (4,6)]
    cells=[(*g,layout) for g in geometries for layout in LAYOUTS]
    operator.measure(out,args.cpu,cells,digest,args.target_ms or 20,modes=dict.fromkeys(ARMS,0),
                     seed=args.seed or 20261102,name='word')
    result=grade(out,'word',digest)
    plan=json.loads((out/'word-protocol.json').read_text())
    result['complete_results']=checked
    result['comparisons']={arm+'/ordinary':selections(out,plan,'ordinary',arm,'word') for arm in ARMS[1:]}
    if args.instructions:
        result['marked_instructions']=instructions(args,out,geometries,digest)
    (out/'report.json').write_text(json.dumps(result,indent=2)+'\n')
    print(f'{checked} complete word returns, {result["admitted_groups"]} admitted groups')
