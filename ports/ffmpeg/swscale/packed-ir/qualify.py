"""Replay published generic map cases on ordinary packed read/write procedures."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
FIXTURE=ROOT/'core/bench/byte-map'

def width(layout): return int(re.search(r'\d+',layout).group())//8
def expand(program):
    def mapproc(line):
        parts=line.split()
        idx=parts.index('map')
        name,*words=parts[idx+1:]
        private='private ' if idx else ''
        inplace,reverse,cap='inplace' in words,'reverse' in words,'with' in words
        words=[w for w in words if w not in ('inplace','reverse')]
        if cap: words=words[:-2]
        if inplace:
            inp,fn=words
            out=inp
            src=dst='plane'
            params='plane:mutbytes'
        else:
            inp,out,fn=words
            src,dst='src','dst'
            params='src:bytes dst:mutbytes'
        i,o=width(inp),width(out)
        if cap: params+=' context:word'
        lines=[
            f'{private}proc {name} in {params} out?:word ok = out err =',
            '  locals length:word count:word residue:word read:word written:word sample:word'+(' capacity:word' if not inplace else '')+(' arg:word' if cap else ''),
            f'  bytes.len length {src}',f'  divmod count residue length {i} ?', '  eq residue 0 ?',
        ]
        if not inplace:
            lines += [f'  bytes.len capacity {dst}',f'  divmod capacity residue capacity {o} ?', '  le count capacity ?']
        lines += ['  set read 0','  set written 0','loop:']
        if reverse:
            lines += ['  eq count 0 -> done element','element:','  sub count count 1',f'  mul read count {i}']
        else: lines += ['  lt read length else done']
        lines += [f'  bytes.read sample {src} read {inp} ?']
        if not reverse: lines += [f'  add read read {i}']
        if cap: lines += ['  set arg context']
        lines += [f'  call {fn} sample'+(' arg' if cap else '')+' ?',f'  bytes.write {dst} written {out} sample ?',f'  add written written {o}','  jump loop','done: set out written','  return ok','end']
        return '\n'.join(lines)
    return re.sub(r'^(?:private )?map .+$',lambda m:mapproc(m.group()),program,flags=re.M)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler-core',type=Path,default=ROOT/'.research-cache/ffmpeg/png-samples-fc5d5d53/core')
    p.add_argument('--lake-bin',type=Path,help='optional directory containing the Lean 4.19 lake executable')
    a=p.parse_args()
    core=a.compiler_core.resolve()
    if a.lake_bin:os.environ['PATH']=str(a.lake_bin.resolve())+os.pathsep+os.environ['PATH']
    compiler=core/'.lake/build/bin/nativeC'
    spec=importlib.util.spec_from_file_location('map_native',FIXTURE/'native.py')
    suite=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(suite)
    suite.CORE=core
    def replace_source(fn):
        def wrapped():
            source,cases=fn()
            return expand(source),cases
        return wrapped
    suite.source_and_cases=replace_source(suite.source_and_cases)
    suite.inplace_source_and_cases=replace_source(suite.inplace_source_and_cases)
    with TemporaryDirectory(prefix='vive-map-effects-') as tmp:
        w=Path(tmp)
        suite.HERE=w
        shutil.copyfile(HERE/'Reference.lean',w/'Compare.lean')
        shutil.copyfile(FIXTURE/'host.c',w/'host.c')
        sys.argv=[__file__,'--bin-dir',str(compiler.parent),'--sanitize']
        suite.main()
        src=w/'reverse.vive'
        src.write_text(expand((FIXTURE/'reverse.vive').read_text()))
        units=[]
        for name in ('alternate','wider','narrow','observed','nested'):
            unit=w/(name+'.c');units.append(unit)
            with unit.open('wb') as output:
                subprocess.run([compiler,'export',src,name,'vive_'+name],stdout=output,check=True)
        hooks=w/'hooks.h'
        hooks.write_text('#include <stddef.h>\nvoid *count_malloc(size_t);\nvoid count_free(void *);\n'
                         '#define VV_MALLOC count_malloc\n#define VV_FREE count_free\n')
        for flags in ([],['-U__BYTE_ORDER__']):
            exe=w/'reverse'
            subprocess.run([os.getenv('CC','cc'),'-std=c11','-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                            *flags,'-I',core/'runtime','-include',hooks,*units,FIXTURE/'reverse.c','-o',exe],check=True)
            subprocess.run([exe],check=True)
    print('The reverse fixtures also matched in native and portable byte order.')


if __name__=='__main__':main()
