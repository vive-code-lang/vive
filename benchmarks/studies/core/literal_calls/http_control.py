"""Replay the rejected 32-bound HTTP call-site selection and its actual header client."""
import json
import os
from pathlib import Path
import re
import subprocess

from benchmarks.studies.core.literal_calls import sources
from benchmarks.studies.core.resources.issuer import elf


def measure(issuers, out, args):
    out.mkdir(exist_ok=True)
    cases=json.loads((sources.HERE/'http-cases.json').read_text())
    selected=cases if args.full else {'json-ok':cases['json-ok']}
    images={}; observations={}
    for role in ('parent','candidate','broad'):
        issuer=issuers['parent' if role=='broad' else role]
        folder=out/role;folder.mkdir(exist_ok=True);unit=folder/'unit.c';obj=unit.with_suffix('.o')
        command=sources.invocation(issuer,'http-header');command[4]='vive_registry_probe'
        with unit.open('wb') as stream:
            subprocess.run(command,env={**os.environ,'VIVE_STDLIB':str(issuer['std'])},stdout=stream,check=True)
        if role=='broad':
            subprocess.run(['git','apply','--whitespace=nowarn',sources.HERE/'broad-http.patch'],cwd=folder,
                           env={**os.environ,'GIT_CEILING_DIRECTORIES':str(out)},check=True)
        subprocess.run([args.cc,'-std=c11','-O2','-fPIC','-I',issuer['core']/'runtime','-c',unit,'-o',obj],check=True)
        images[role]=folder/'http';subprocess.run([args.cc,'-std=c11','-O2',sources.HERE/'http_client.c',obj,'-o',images[role]],check=True)
        observations[role]={'object':elf(obj),'selected_sites':unit.read_text().count('[[clang::always_inline]]'),'cases':{}}
    for name,values in selected.items():
        baseline=None
        for role,app in images.items():
            cmd=[app,*map(str,values)]; image=subprocess.check_output(cmd)
            if baseline is None:baseline=image
            if image!=baseline:raise ValueError(f'{role} changed {name} HTTP status, length or destination bytes')
            counts=[]
            if not args.check_only:
                for rep in range(2 if args.full else 1):
                    profile=app.parent/f'{name}-{rep}.callgrind'
                    counted=subprocess.check_output(['valgrind','--tool=callgrind','--collect-atstart=no','--toggle-collect=vive_registry_probe',
                                                     '--log-file='+str(profile.with_suffix('.log')),'--callgrind-out-file='+str(profile),*cmd])
                    if counted!=baseline:raise ValueError(f'{role} changed measured HTTP output')
                    counts.append(int(re.search(r'(?m)^totals: (\d+)$',profile.read_text())[1]))
            status,length=map(int,image.split(b'\n',1)[0].split())
            observations[role]['cases'][name]={'status':status,'length':length,'output_bytes':len(image.split(b'\n',1)[1]),'worker_Ir':counts}
    return observations
