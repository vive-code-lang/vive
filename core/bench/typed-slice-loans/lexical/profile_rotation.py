"""Count instructions during checked child rotation and the corresponding Rust slice call."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[2]


def run(args):
    return subprocess.run(args,text=True,check=True,stdout=subprocess.PIPE).stdout


def checked_objects(out, core, library, inputs, cc):
    template=(inputs/'rotation_cost.vive.in').read_text()
    program=f'import "{os.path.relpath(library,out)}" (slice_rotate_left_mut, slice_rotate_right_mut)\n'
    program+='''extern c proc mark = rotation_meter in active:word ok = err =
proc rotate_suffix<T>(left:mutslice<T>, right:mutslice<T>, amount:word, direction:word) ok = err =
  eq direction 0 -> forward backward
forward:
  call slice_rotate_left_mut<T> right amount ?
  return ok
backward:
  call slice_rotate_right_mut<T> right amount ?
  return ok
end
'''
    for kind,ty,make,read in [('words','word','set item i','set value item'),('boxes','owner','owner.from item i else failed','owner.load value item 0 else failed_item')]:
        program+='\n'+template.replace('TYPE',ty).replace('KIND',kind).replace('MAKE',make).replace('READ',read)
    src=out/'rotation.vive';src.write_text(program)
    objs=[]
    for kind in ('words','boxes'):
        entry='rotate_'+kind
        unit=out/(entry+'.c')
        unit.write_text(run([core/'.lake/build/bin/nativeC','export',src,entry,'vive_'+entry,'--trust-foreign-module',src]))
        obj=out/(entry+'.o')
        run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',core/'runtime','-c',unit,'-o',obj])
        objs.append(obj)
    return objs


def link_client(out, inputs, cc, rust, objects, link_args=()):
    marker=out/'marker.o'
    run([cc,'-O3','-c',inputs/'rotation_meter.c','-o',marker])
    run(['ar','rcs',out/'librotation.a',*objects,marker])
    client=out/'client'
    run([rust,'--edition=2024','-O','-Ctarget-cpu=x86-64-v3','-Clinker='+cc,inputs/'rotation_meter.rs',
         '-L','native='+str(out),'-l','static=rotation',*link_args,'-o',client])
    return client


def profile(out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    version=run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    objects=checked_objects(out, CORE, CORE/'std/slice_rotate.vive', HERE, cc)
    client=link_client(out, HERE, cc, rust, objects)
    rows=[]
    for n in (4096,65536):
        outer=0 if n==4096 else n//4
        length=n-outer
        for amount in (0,1,length//2,length-1):
            for right in (0,1):
                for boxed in (0,1):
                    fields=(n,outer,amount,right,boxed)
                    row=dict(n=n,outer=outer,amount=amount,right=right,boxed=boxed)
                    digests=[]
                    for arm in ('rust','vive'):
                        stem='-'.join(map(str,fields))+'-'+arm
                        raw=out/(stem+'.callgrind')
                        proc=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no',
                                             '--callgrind-out-file='+str(raw),client,arm,*map(str,fields)],
                                            capture_output=True,text=True,check=True)
                        (out/(stem+'.stdout')).write_text(proc.stdout)
                        (out/(stem+'.stderr')).write_text(proc.stderr)
                        digests.append(int(proc.stdout))
                        row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
                    assert digests[0]==digests[1]
                    row['digest']=digests[0];rows.append(row)
                    print(row,flush=True)
    facts=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),rust=version,
               metric='Callgrind instructions during the outer split and selected rotation',rows=rows)
    (out/'qualification.json').write_text(json.dumps(facts,indent=2)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('out',type=Path)
    profile(parser.parse_args().out)
