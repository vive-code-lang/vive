"""Compare registered software video filters through real FFmpeg graphs."""
import argparse
from pathlib import Path
import subprocess
import tempfile


# Each case consumes six 18x12 frames per stream. A stream's packet time base
# differs from its neighbor's so framesync and interleave must advance both.
CASES = (
    ('yuv420p', 'copy'), ('yuv444p16le', 'vflip,copy'), ('yuv422p10le', 'swapuv'),
    ('rgb24', 'hflip'), ('yuv420p', 'hflip'), ('gbrp16le', 'hflip'), ('bayer_rggb8', 'vflip'),
    ('yuv420p', 'setsar=5/4,setdar=13/11'), ('yuv420p', 'crop=9:7:3:1:exact=1'),
    ('gbrp16le', 'vflip,crop=iw-3:ih-1:1:1'),
    ('yuv444p', 'setparams=range=full:color_primaries=bt709:colorspace=bt709,setfield=tff'),
    ('yuv420p', 'setrange=full'),
    ('gray16le', 'field=top'), ('gray16le', 'field=bottom'),
    ('yuv420p', 'setfield=bff,fieldorder=tff'), ('yuv420p', 'setfield=tff,fieldorder=bff'),
    ('yuv422p10le', 'setfield=tff,separatefields'), ('yuv422p10le', 'weave'),
    ('yuv422p10le', 'doubleweave'), ('yuv444p', 'il=luma_mode=d:chroma_mode=i:luma_swap=1'),
    ('yuva420p', '[0:v]extractplanes=y+u+v+a[o0][o1][o2][o3]'),
    ('rgba', '[0:v]extractplanes=b+r[o0][o1]'), ('rgba64le', 'alphaextract'),
    ('gbrp16le', 'shuffleplanes=1:1:0'), ('gray gray gray', '[0:v][1:v][2:v]mergeplanes=0x001020:yuv444p[o0]'),
    ('yuv420p', '[0:v]split=2[o0][o1]'), ('gray gray', '[0:v][1:v]interleave=duration=longest[o0]'),
    ('s16le', '[0:a]asplit=2[o0][o1]'), ('s16le s16le', '[0:a][1:a]ainterleave=duration=longest[o0]'),
)


def compare(stock, surface, directory):
    total = count = 0
    width, height = 18, 12
    pixels = width * height
    lengths = {'gray':pixels, 'gray16le':2*pixels, 'bayer_rggb8':pixels, 'rgb24':3*pixels,
               'rgba':4*pixels, 'rgba64le':8*pixels, 'yuv420p':3*pixels//2, 'yuva420p':5*pixels//2,
               'yuv422p10le':4*pixels, 'yuv444p':3*pixels, 'yuv444p16le':6*pixels, 'gbrp16le':6*pixels,
               's16le':196}
    for formats,graph in CASES:
        audio = formats.split()[0] == 's16le'
        inputs = []
        for i,fmt in enumerate(formats.split()):
            path = directory / f'{fmt}-{i}'
            if not path.exists():
                size = 6 * lengths[fmt]
                path.write_bytes(bytes((b * 53 + (b >> 4) * 13 + i * 71) & 255 for b in range(size)))
            inputs += (['-f','s16le','-ar','48000','-ac','1'] if audio else
                       ['-f','rawvideo','-pixel_format',fmt,'-video_size',f'{width}x{height}','-framerate',str(7+i)])
            inputs += ['-i',path]
        if not graph.startswith('['):
            graph = f'[0:v]{graph}[o0]'
        outputs = [arg for i in range(graph.count('[o')) for arg in ('-map',f'[o{i}]')]
        codec = ['-c:a','pcm_s16le'] if audio else ['-fps_mode','passthrough','-c:v','rawvideo','-threads','1']
        modes = ((),('-cpuflags','0')) if 'hflip' in graph else ((),)
        for dispatch in modes:
            args = ['-nostdin','-loglevel','error','-bitexact','-filter_complex_threads','2',*dispatch,*inputs,
                    '-filter_complex',graph,*outputs,*codec,'-fflags','+bitexact','-flags','+bitexact','-f','nut','-']
            expected, got = (subprocess.check_output([program,*args]) for program in (stock,surface))
            if got != expected:
                at = next((i for i,(a,b) in enumerate(zip(expected,got)) if a!=b),min(len(expected),len(got)))
                raise ValueError(f'{formats} {graph}: first difference in NUT stream at byte {at}')
            total += len(got)
            count += 1
    return count,total


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('surface', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        count,total = compare(args.stock,args.surface,Path(work))
    print(f'{count} registered graphs, {total} exact packet, timestamp and stream-header bytes')
