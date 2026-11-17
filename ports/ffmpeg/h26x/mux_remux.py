"""Compare packet metadata and decoded frames after remuxing the original input in each container."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def run(tool, args, cwd):
    r = subprocess.run([tool, *args], cwd=cwd, capture_output=True)
    log = re.sub(rb' @ 0x[\da-f]+', b'', r.stderr)
    return r.returncode, r.stdout, log


def transcode(build, clip, kind, cwd):
    target = 'sample.' + kind
    ffmpeg, ffprobe = build / 'ffmpeg', build / 'ffprobe'
    quiet = ['-nostdin', '-hide_banner', '-loglevel', 'error', '-y']
    mux = run(ffmpeg, [*quiet, '-fflags', '+genpts+bitexact', '-i',clip,'-map','0:v:0','-c','copy',
                       '-frames:v','12','-map_metadata','-1','-fflags','+bitexact','-f',kind,target], cwd)
    output = cwd / target
    container = output.read_bytes() if output.exists() else b''
    if mux[0]:
        return mux, container, (), ()
    packets = run(ffprobe, ['-v','error','-show_entries',
                            'stream=index,codec_name,codec_tag_string,extradata_size,width,height:packet=size,pts,dts,flags',
                            '-of','compact',target],cwd)
    planes = run(ffmpeg,[*quiet,'-threads','1','-i',target,'-map','0:v:0','-f','framemd5','-'],cwd)
    return mux, container, packets, planes


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('vive', type=Path)
    p.add_argument('clips', type=Path, nargs='+')
    p.add_argument('--containers', nargs='+', default=('mp4','mov','matroska','flv'))
    a=p.parse_args()
    good=refused=frames=0
    with tempfile.TemporaryDirectory(prefix='hevc-mux-') as temp:
        for clip in a.clips:
            for kind in a.containers:
                outputs=[]
                for label,build in (('stock', a.stock),('vive', a.vive)):
                    cwd=Path(temp)/label
                    cwd.mkdir(exist_ok=True)
                    outputs.append(transcode(build.resolve(), clip.resolve(), kind, cwd))
                if outputs[0] != outputs[1]:
                    details=[(x[0], len(x[1]), x[2] and x[2][0], x[3] and x[3][0]) for x in outputs]
                    changed=[i for i,(left,right) in enumerate(zip(*outputs)) if left != right]
                    raise ValueError(f'{clip.name} -> {kind}: outputs {changed} differ; {details}')
                mux, _, probe, decode = outputs[0]
                if mux[0]:
                    refused+=1
                else:
                    if probe[0] or decode[0]:
                        raise ValueError(f'{clip.name} -> {kind}: accepted file failed to read: {probe[2]} {decode[2]}')
                    good+=1
                    frames+=sum(bool(re.match(rb'\s*\d+,',row)) for row in decode[1].splitlines())
    print(f'{good} matching containers, {refused} matching muxer refusals, {frames} matching decoded frame checksums')


if __name__=='__main__':
    main()
