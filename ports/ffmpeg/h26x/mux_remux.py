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


def decoder_failure(result):
    status, data, diagnostic = result
    if status:
        # Decoder, filter and encoder threads can finish in any order on a
        # rejected stream. Preserve the exact messages in each producer.
        threads = {}
        producer = b''
        for line in diagnostic.splitlines():
            match = re.match(rb'(\[[^]]+\])', line)
            if match:
                producer = match[1]
            threads.setdefault(producer, []).append(line)
        return status, data, sorted(threads.items())
    return result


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
    p.add_argument('--decoder-refusal', action='append', default=[], metavar='INPUT',
                   help='include a pinned input whose codec features FFmpeg may refuse to decode')
    a=p.parse_args()
    good=refused=decoder_refusals=frames=0
    with tempfile.TemporaryDirectory(prefix='hevc-mux-') as temp:
        for clip in a.clips:
            for kind in a.containers:
                outputs=[]
                for label,build in (('stock', a.stock),('vive', a.vive)):
                    cwd=Path(temp)/label
                    cwd.mkdir(exist_ok=True)
                    output = transcode(build.resolve(), clip.resolve(), kind, cwd)
                    if clip.name in a.decoder_refusal and output[3]:
                        output = (*output[:3], decoder_failure(output[3]))
                    outputs.append(output)
                if outputs[0] != outputs[1]:
                    details=[(x[0], len(x[1]), x[2] and x[2][0], x[3] and x[3][0]) for x in outputs]
                    changed=[i for i,(left,right) in enumerate(zip(*outputs)) if left != right]
                    raise ValueError(f'{clip.name} -> {kind}: outputs {changed} differ; {details}')
                mux, _, probe, decode = outputs[0]
                if mux[0]:
                    refused+=1
                else:
                    if probe[0] or (decode[0] and clip.name not in a.decoder_refusal):
                        raise ValueError(f'{clip.name} -> {kind}: accepted file failed to read: {probe[2]} {decode[2]}')
                    good+=1
                    decoder_refusals+=int(bool(decode[0]))
                    frames+=sum(bool(re.match(rb'\s*\d+,',row)) for row in decode[1].splitlines())
    print(f'{good} matching containers, {refused} matching muxer refusals, {decoder_refusals} matching decoder refusals, {frames} matching decoded frame checksums')


if __name__=='__main__':
    main()
