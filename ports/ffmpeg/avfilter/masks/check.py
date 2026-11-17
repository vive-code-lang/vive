"""Compare every synchronized mask registration and buffer depth through FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

FILTERS = {'threshold':4, 'maskedclamp':3, 'maskedthreshold':2, 'maskedmerge':3,
           'maskedmin':3, 'maskedmax':3}


def inputs(work, fmt, count, width, height, sizes):
    paths=[]
    for i in range(count):
        path=work/f'{fmt}-{i}'
        if not path.is_file():
            import struct
            size=sizes[fmt]
            samples=[]
            for j in range((6+i%2)*size):
                n=(j*97 + i*136 + (j>>3)*11) ^ (i*223 + j//5)
                if fmt.endswith('f32le'):
                    samples.append(struct.pack('<f', ((n%271) - (63 if i!=2 else 0))/121.0))
                elif '16' in fmt or '10' in fmt:
                    samples.append(struct.pack('<H',n & (1023 if '10' in fmt else 65535)))
                else:
                    samples.append(bytes((n & 255,)))
            path.write_bytes(b''.join(samples))
        paths.extend(('-f','rawvideo','-pixel_format',fmt,'-video_size',f'{width}x{height}',
                      '-framerate',str(7+i),'-i',path))
    return paths


def check(stock, surface, work):
    w,h=19,13
    chroma=((w+1)//2)*((h+1)//2)
    sizes={'gray':w*h,'gray16le':w*h,'yuva420p':2*w*h+2*chroma,'yuv420p10le':w*h+2*chroma,
           'gbrpf32le':3*w*h}
    count=total=0
    for name,n in FILTERS.items():
        for fmt in sizes:
            if fmt=='gbrpf32le' and name not in ('maskedmerge','maskedmin','maskedmax'):
                continue
            base=inputs(work,fmt,n,w,h,sizes)
            opts={'maskedclamp':':undershoot=41:overshoot=33','maskedthreshold':':threshold=43'}.get(name,'')
            variants=('','enable=between(t\\,0.13\\,0.72)')
            for active in variants:
                args='planes='+('5' if active else '15')+opts
                if name=='maskedthreshold':args+=':mode='+('diff' if active else 'abs')
                if active:args+=':'+active
                graph=''.join(f'[{i}:v]' for i in range(n))+name+'='+args+'[v]'
                cmd=['-v','error','-nostdin','-bitexact','-filter_complex_threads','3',*base,'-filter_complex',graph,
                     '-map','[v]','-c:v','rawvideo','-threads','1','-fps_mode','passthrough','-flags','+bitexact',
                     '-fflags','+bitexact','-f','nut','-']
                result=[subprocess.check_output([prog,*cmd]) for prog in (stock,surface)]
                if result[0]!=result[1]:
                    i=next((i for i,(a,b) in enumerate(zip(*result)) if a!=b),min(map(len,result)))
                    raise ValueError(f'{fmt} {name} {args} first differed at NUT byte {i}')
                count+=1;total+=len(result[0])
    return count,total


def special_values(stock, surface, work):
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here.parents[1]))
    from upstream.avclient import client_link
    results = []
    for name, executable in (('stock', stock), ('surface', surface)):
        build = executable.resolve().parent
        exe = work / ('mask-fp-' + name)
        cmd = client_link(build)
        i = cmd.index('ffprobe_g')
        cmd[i:i+1] = [exe, '-std=c17', '-I', build, '-I', build / 'src', here / 'special.c']
        subprocess.run(cmd, cwd=build, check=True)
        results.append([subprocess.check_output([exe, f]) for f in ('maskedmerge', 'maskedmin', 'maskedmax')])
    if results[0] != results[1]:
        raise ValueError('Floating mask samples or caller-visible exception flags differed')
    return sum(map(len, results[0]))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('stock',type=Path);p.add_argument('surface',type=Path);p.add_argument('--float-flags', action='store_true');a=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        count,size=check(a.stock,a.surface,Path(tmp))
        if a.float_flags:
            observed = special_values(a.stock, a.surface, Path(tmp))
            print(f'{observed} matching floating output and exception-flag bytes in four rounding modes')
    print(f'{count} registered mask graphs matched {size} exact packet and stream bytes')
