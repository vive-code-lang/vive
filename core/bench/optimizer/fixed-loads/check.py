"""Exercise grouped literal reads on full inputs, partial reads and bypassed heads."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def many():
    lines = ['import storage','proc many in words:span out?:word ok = out err =',
             '  locals value:word','  set value 77']
    lines += [f'  span.load value words {i} else done' for i in range(19)]
    lines += ['done:', '  set out value', '  return ok', 'end']
    return '\n'.join(lines)+'\n'


def long_pick():
    """Enter one of eight positions in a 67-read run starting at word two."""
    entries = [0, 15, 16, 62, 63, 64, 65, 66]
    lines = ['import storage', 'proc long_pick in words:span mode:word out?:word ok = out err =',
             '  locals value:word', '  set value 45']
    for mode, offset in enumerate(entries[1:], 1):
        lines += [f'  eq mode {mode} -> at{offset} next{mode}', f'next{mode}:']
    for offset in range(67):
        if offset in entries:
            lines.append(f'at{offset}:')
        lines.append(f'  span.load value words {offset+2} else short')
    lines += ['  add out value 131', '  return ok', 'short:', '  set out value', '  return ok', 'end']
    return '\n'.join(lines)+'\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler', type=Path, default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--sanitize', action='store_true')
    p.add_argument('--reference', action='store_true', help='run the checked interpreter over the corresponding cases')
    args = p.parse_args()
    with TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        sources = {}
        for name, program in [('many', many()), ('long_pick', long_pick())]:
            sources[name] = tmp/(name+'.vive')
            sources[name].write_text(program)
        if args.reference:
            subprocess.run([os.environ.get('LAKE','lake'),'env','lean','--run',HERE/'Reference.lean',
                            HERE/'reads.vive',sources['long_pick']],cwd=CORE,check=True)
        units = []
        for name in ('observe','extents','extreme','nested','owned','picked','borrowed','many','long_pick'):
            source = sources.get(name, HERE/'reads.vive')
            unit = tmp/(name+'.c')
            with unit.open('w') as out:
                subprocess.run([args.compiler.resolve(),'export',source,name,'vive_'+name],stdout=out,check=True)
            units.append(unit)
        flags = ['-O1','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-pie','-no-pie'] if args.sanitize else ['-O3']
        exe = tmp/'host'
        subprocess.run([os.environ.get('CC','cc'),'-std=c11',*flags,'-I',CORE/'runtime',
                        '-include',HERE/'alloc.h',*units,HERE/'host.c','-o',exe],check=True)
        subprocess.run([exe],check=True)


if __name__ == '__main__':
    main()
