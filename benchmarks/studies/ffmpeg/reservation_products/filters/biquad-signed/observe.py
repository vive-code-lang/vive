"""Observe MXCSR and the historical signed conversion counters in the real process."""
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
COUNTERS=('integer_refused','integer_accepted','machine_refused','machine_accepted','row_refused','row_accepted',
          'ftz0_daz0','ftz0_daz1','ftz1_daz0','ftz1_daz1')


def native(program, arguments, ftz):
    env = os.environ | {'VBI_FTZ':str(ftz)}
    before=resource.getrusage(resource.RUSAGE_CHILDREN); start=time.monotonic_ns()
    run=subprocess.run([program,*arguments],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    elapsed=time.monotonic_ns()-start; after=resource.getrusage(resource.RUSAGE_CHILDREN)
    reg=re.search(rb'^vbi-mxcsr (\w+) (\w+) (\w+)$',run.stderr,re.M)
    last=re.search(rb'^vbi-mxcsr-exit (\w+)$',run.stderr,re.M)
    state=[int(x,16) for x in reg.groups()]
    if state[1]!=state[2] or (state[2]>>15)&1!=ftz or not last or len(run.stdout)!=246960:
        raise ValueError('FFmpeg changed the requested FTZ state or the output size')
    metrics={'operation_ns':elapsed,'child_cpu_ns':round((after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime)*1e9),
             'requested_mxcsr':state[1],'initial_mxcsr':state[2],'last_mxcsr':int(last[1],16),'pcm_bytes':len(run.stdout)}
    tap=re.search(rb'vbi-scalar (\d+) (\d+) (\d+) (\d+) (\d+) (\d+); mxcsr (\d+) (\d+) (\d+) (\d+)',run.stderr)
    if tap:metrics.update(zip(COUNTERS,map(int,tap.groups())))
    return run.stdout,metrics


def main():
    mode,label,role,record,plain,tapped,pmu,*arguments=sys.argv[1:]
    ftz=int(label[-1]);expected=json.loads((ROOT/'scalar-observations.json').read_text())[label]
    if mode in ('proof','counts','native'):
        pixels,stats=native(plain if mode!='counts' or role=='stock' else tapped,arguments,ftz)
        if mode=='proof' and role!='stock':
            replay,stats=native(tapped,arguments,ftz)
            if replay!=pixels:raise ValueError('counter observer changed PCM')
        if mode in ('proof','counts') and role!='stock' and [stats[k] for k in COUNTERS]!=expected[role]:
            raise ValueError(f'{role} {label} changed the historical scalar or row decisions')
        if mode=='proof':
            Path(record).write_text(json.dumps(stats,indent=2)+'\n');sys.stdout.buffer.write(pixels)
        else:print(json.dumps(stats))
        return
    env=os.environ|{'VBI_FTZ':str(ftz)}
    if mode=='pmu':
        result=subprocess.run([pmu,plain,*arguments],env=env,capture_output=True)
        if result.returncode==77:
            errno=int(re.search(rb'vbi-pmu-unavailable errno=(\d+)',result.stderr)[1]);print(json.dumps({'hardware_counter_available':0,'kernel_errno':errno}));return
        result.check_returncode();c=re.search(rb'vbi-retired (\d+) (\d+) (\d+)',result.stderr)
        if len(result.stdout)!=246960:raise ValueError('hardware observer changed PCM size')
        print(json.dumps({'hardware_counter_available':1,'retired_instructions':int(c[1]),'time_enabled':int(c[2]),'time_running':int(c[3])}));return
    run=subprocess.run(['valgrind','--quiet','--tool=none',plain,*arguments],env=env,capture_output=True)
    state=re.search(rb'^vbi-mxcsr (\w+) (\w+) (\w+)$',run.stderr,re.M); requested,actual=(int(x,16) for x in state.groups()[1:]);
    if run.returncode==78 and not run.stdout and requested!=actual:
        print(json.dumps({'environment_refused':1,'requested_mxcsr':requested,'actual_mxcsr':actual}));return
    run.check_returncode()
    if len(run.stdout)!=246960 or requested!=actual:raise ValueError('Valgrind environment/output differs')
    print(json.dumps({'environment_refused':0,'requested_mxcsr':requested,'actual_mxcsr':actual}))


if __name__=='__main__':main()
