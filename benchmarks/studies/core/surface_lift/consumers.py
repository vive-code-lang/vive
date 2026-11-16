"""Compare the actual compiled callers across a production source move."""
import argparse
import json
import subprocess
import sys
import re
import tarfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.compiler_exports.mixed_packages import instructions
from benchmarks.studies.core.surface_lift.qualify import BASE, PROC, git
from benchmarks.studies.core.surface_lift.compile import procedures
from concurrent.futures import ThreadPoolExecutor


def baseline(base, directory):
    directory.mkdir(parents=True,exist_ok=True)
    # Shipping worktrees can advance. Use Git's image of the chosen language baseline.
    proc=subprocess.Popen(['git','-C',ROOT,'archive',base,'core/std','ports/defradb','ports/ffmpeg'],stdout=subprocess.PIPE)
    with tarfile.open(fileobj=proc.stdout,mode='r|') as archive:
        archive.extractall(directory,filter='data')
    if proc.wait():
        raise ValueError('could not materialize original production modules')


def caller_targets(base, paths=None):
    all_paths=git('ls-files','core/std/*.vive','ports/**/*.vive').splitlines()
    moved=procedures(all_paths,base)
    changes={name for path,name,_,_ in moved}
    # Select real direct callers from the owning file and its file importers.
    # Public scalar/byte roots with a fresh word are valid C export roots.
    owners={path for path,*_ in moved}
    targets=[]
    for path in all_paths:
        if paths and path not in paths:
            continue
        if not str(path).startswith(('core/std/','ports/ffmpeg/','ports/defradb/')) or set(Path(path).parts)&{'tests','fixtures','results','bench','upstream','authoring'}:
            continue
        text=(ROOT/path).read_text()
        deps={str(((ROOT/path).parent/p.split()[1]).resolve().relative_to(ROOT))
              for p in text.splitlines() if p.startswith('import ') and p.split()[1].endswith('.vive')}
        if path not in owners and not deps&owners:
            continue
        for m in PROC.finditer(text):
            if (m[1].startswith(('private ','policy ')) or '?:word' not in m[1] or
                changes.isdisjoint(re.findall(r'\b(?:call|invoke)\s+(\w+)',m[3]))):
                continue
            slots=[x for x in m[1].partition(' in ')[2].partition(' ok ')[0].split() if x!='val']
            if all(x.split(':')[-1] in ('word','bytes','mutbytes') for x in slots):
                targets.append((path,m[2]))
    return targets


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--paths',nargs='*')
    p.add_argument('--base',default=BASE)
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    originals=a.work/'originals';baseline(a.base,originals)
    targets=caller_targets(a.base,a.paths)
    native=ROOT/'core/.lake/build/bin/nativeC'
    def check(pair):
        i,(path,name)=pair
        row=dict(path=path,name=name)
        arms=[]
        for key,repo in [('core',originals),('surface',ROOT)]:
            c=a.work/f'{i}-{key}.c';obj=c.with_suffix('.o')
            with c.open('wb') as dst:
                exported=subprocess.run([native,'export',repo/path,name,'vive_caller'],stdout=dst,stderr=subprocess.PIPE)
            if exported.returncode:
                row[key+'_export_error']=exported.stderr.decode(errors='replace').strip().splitlines()[:2]
                arms.append(None);continue
            subprocess.run(['clang','-std=c11','-O3','-fPIC','-I',ROOT/'core/runtime','-c',c,'-o',obj],check=True,capture_output=True)
            arms.append(instructions(obj,c.with_suffix('.text')))
        if all(a is not None for a in arms):
            row.update(identical=arms[0]==arms[1],text_bytes=list(map(len,arms)))
        return row
    with ThreadPoolExecutor() as pool:
        results=list(pool.map(check,enumerate(targets)))
    d=dict(base=a.base,revision=git('rev-parse','HEAD').strip(),callers=results)
    a.output.write_text(json.dumps(d,indent=2)+'\n')
    ok=[v for v in results if 'identical' in v]
    print(f'{len(targets)} caller roots, {len(ok)} paired exports, {sum(v["identical"] for v in ok)} byte-identical')


if __name__=='__main__':
    main()
