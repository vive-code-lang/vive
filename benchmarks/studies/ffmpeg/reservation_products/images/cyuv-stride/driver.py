"""Compare the two original compiler transitions in registered CYUV/Aura decoder frames."""
from functools import partial
from pathlib import Path
import importlib.util
import json
import sys

from model import Job
from registered import exact

HERE = Path(__file__).resolve().parent


def local(name):
    spec = importlib.util.spec_from_file_location('cyuv_stride_'+name,HERE/(name+'.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def build(study,args):
    local('build').build(study,args)


def jobs(study,products,work):
    port = study.source(products.sources,'port')/'ports/ffmpeg/cyuv'
    actors = {a:study.exe(products,a) for a in study.manifest['arms']}
    result = []
    for key,codec,fmt,width,height,packet,golden in local('fixtures').fixtures(port,work/'media'):
        for stage in ('cycles','runs'):
            chosen = {a:x for a,x in actors.items() if a.startswith(stage+'-')}
            for shared in (False,True):
                label = stage+'-'+key+('-shared' if shared else '-separate')
                reps = 64 if height<=128 else 16 if height<=512 else 4
                outputs = {a:work/(label+'-'+a+'.pixels') for a in chosen}
                commands,proofs = {},{}
                for arm,exe in chosen.items():
                    role = arm.split('-',1)[1]
                    prefix = [sys.executable,HERE/'observe.py',role,fmt]
                    shape = [codec,width,height,int(shared)]
                    commands[arm] = [*prefix,0,'-',exe,*shape,reps,0,packet,golden,'-']
                    observed = exe if role=='stock' else exe.with_name('observe')
                    proofs[arm] = [*prefix,1,work/(label+'-'+arm+'.counters.json'),observed,*shape,3,1,packet,golden,outputs[arm]]
                result.append(Job(label,commands,partial(exact,golden.read_bytes()),reps,'registered frame',
                                  inner_timer=lambda p:json.loads(p.read_text()),qualification=proofs,output_files=outputs))
    return result
