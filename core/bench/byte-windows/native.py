"""Exercise checked call-scoped byte ranges against guarded native storage."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
UNSAFE = '''private proc consume in buf:bytes item:owner out?:word ok buf out err buf
  drop item
  bytes.load out buf 0 ?
  return ok
end
proc caller in buf:bytes start:word size:word out?:word ok = out err =
  locals item:owner
  owner.from item 9 ?
  call consume buf[start,size] item out else refused
  return ok
refused: return err
end
'''

# Sorting by start encounters b and c first. The source diagnostic should name a and d.
OVERLAPS = '''private proc use in a:mutbytes b:mutbytes c:mutbytes d:mutbytes ok = err =
  return ok
end
proc caller in buf:mutbytes ok = err =
  call use buf[8,2] buf[0,2] buf[1,2] buf[9,2] ?
  return ok
end
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin-dir', type=Path, default=CORE/'.lake/build/bin')
    parser.add_argument('--sanitize', action='store_true')
    opts = parser.parse_args(); native = opts.bin_dir/'nativeC'
    with TemporaryDirectory() as name:
        tmp = Path(name); src = HERE/'native.vive'; generated = []
        roots = [(src, proc) for proc in ['projected','measure','shared','captured','custody','siblings','empty_siblings','empty_whole','nested_prefix']]
        roots.extend([(HERE/'borrowed.vive', 'tagged_rows'), (HERE/'visitor.vive', 'paint_range')])
        for module, proc in roots:
            unit = tmp/(proc+'.c')
            with unit.open('w') as output:
                subprocess.run([native,'export',module,proc,'vive_'+proc],stdout=output,check=True)
            generated.append(unit)
        hooks = tmp/'hooks.h'
        hooks.write_text('#include <stddef.h>\nvoid *window_malloc(size_t);\nvoid window_free(void *);\n'
                         '#define VV_MALLOC window_malloc\n#define VV_FREE window_free\n')
        flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if opts.sanitize else []
        subprocess.run([os.environ.get('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime','-include',hooks,
                        *generated,HERE/'host.c','-o',tmp/'host'],check=True)
        subprocess.run([tmp/'host'],check=True)
        source = src.read_text(); invalid = tmp/'invalid.vive'
        for text, reason in [
            (UNSAFE, 'window preflight and call refusal'),
            (OVERLAPS, 'cannot prove buf[8,2] and buf[9,2] disjoint'),
            ((HERE/'split-at.vive').read_text().replace('buf[width,width] width ?', 'buf[0,width] width ?', 1),
             'cannot prove buf[0,width] and buf[0,width] disjoint'),
            *((source.replace('call lengths src[a,n] dst[b,m]', 'call lengths ' + views), 'duplicate slot in call')
              for views in ('dst[0,2] dst[1,1]', 'dst[a,2] dst[3,2]', 'dst dst[3,2]', 'dst[3,2] dst', 'dst[0,n] dst',
                            'dst[18446744073709551615,2] dst[18446744073709551614,2]')),
            (source.replace('proc measure in src:bytes dst:mutbytes', 'proc measure in src:bytes dst:bytes'), 'mutbytes'),
            (source.replace('dst[start,width]', 'start[start,width]'), 'cannot supply a window'),
            (source.replace('dst[start,width]', 'dst[start]'), 'view[offset,count]'),
            (source.replace('call reassign dst[start,width]', 'locals absent:word\n  call reassign dst[absent,width]'),
             "'absent' is not definitely live"),
        ]:
            invalid.write_text(text)
            r = subprocess.run([opts.bin_dir/'vive','check',invalid],text=True,capture_output=True)
            assert r.returncode and reason in r.stderr, r.stderr
    print('native byte windows: guarded ranges, full parent restoration, retained effects on refusal/fault, ownership and invalid actuals passed')

if __name__ == '__main__':
    main()
