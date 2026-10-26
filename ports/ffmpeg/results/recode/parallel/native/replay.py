"""Exercise the real checked recode entry points and the native launch boundary."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[3]
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(PORT/'upstream'))
from avclient import client_link
from recode.check import compare_file
from recode.stock_check import COLUMNS, command, make_source, media


def run(argv, **kwargs):
    return subprocess.run(argv, capture_output=True, timeout=30, **kwargs)


def command_line(app, src, output, cap):
    return [app, '-y', '-f', 'matroska', '-i', src, '-map', '0:v:0', '-an', '-c:v', 'mpeg4',
            '-bf', '2', '-g', '12', '-q:v', '3', '-threads:v', '1', '-frames:v', str(cap),
            '-f', 'matroska', output]


def probe(tmp, ffmpeg, build, source, *, sanitize=False, failed_join=False):
    # Rename two functions in parallel.c alone for the synthetic join case.
    # All checked stages, FFmpeg callbacks, frame transfers and I/O stay live.
    link = client_link(ffmpeg)
    flags = ['-std=c11', '-O1', '-pthread', '-DVIVE_PARALLEL_RECODE', '-DVIVE_WITH_HFLIP',
             '-DVIVE_WITH_QOI_PIPE', '-I', ffmpeg, '-I', (ffmpeg/'src').resolve(),
             '-I', source/'recode']
    if sanitize:
        flags += ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']
    mode = 'join' if failed_join else 'command'
    renames = ['-Dpthread_join=probe_join','-Dvp_unbind_decoder_command=probe_unbind'] if failed_join else []
    launch = tmp/f'{mode}-launch.o'
    subprocess.run([link[0],*flags,*renames,'-c',source/'recode/parallel.c','-o',launch], check=True)
    inputs = [source/path for path in ('encode/host.c','transcode/host.c','recode/host.c',
                                      'media_io.c','recode/pipe_reader.c')]
    objects = [build/(name+'.o') for name in ('parallel_decode','parallel_encode','transcode','encode_mpeg4',
                                               'range_luma','range_chroma','hflip_row','qoi_encode_frame')]
    exe = tmp/f'{mode}-probe'
    i = link.index('ffprobe_g')
    link[i:i+1] = [exe,*flags,HERE/f'{mode}_probe.c',launch,*inputs,*objects,'-lz']
    subprocess.run(link,cwd=ffmpeg,check=True)
    return exe


def compare(stock, actual, expected, frames):
    ffmpeg, ffprobe = stock/'ffmpeg', stock/'ffprobe'
    return compare_file(ffmpeg,ffprobe,actual.name,actual,expected,media(ffmpeg,ffprobe,expected),frames)


def concurrent(exe, inputs, serial, stock, tmp):
    src = [tmp/'long-in.mkv', tmp/'short-in.mkv']
    dst = [tmp/'long-out.mkv', tmp/'short-out.mkv']
    for old, new in zip(inputs,src):
        shutil.copyfile(old,new)
    result = run([exe,src[0],dst[0],src[1],dst[1]])
    assert not result.returncode, (result.stdout,result.stderr)
    outputs = []
    for actual, copy, original, cap in zip(dst,src,inputs,(4,2)):
        assert copy.read_bytes() == original.read_bytes()
        expected = tmp/f'serial-{cap}.mkv'
        control = run(command_line(serial,copy,expected,cap))
        assert not control.returncode, control.stderr
        outputs.append(compare(stock,actual,expected,cap))
    return {'raw':result.stdout.decode().strip(), 'outputs':outputs}


def retarget(app, source, reference, stock, tmp, library):
    rows = []
    data = source.read_bytes()
    for name in ('held','neighbor'):
        d = tmp/name
        d.mkdir()
        held, neighbor, watch, replacement = (d/p for p in ('held','neighbor','watch','replacement'))
        held.write_bytes(data)
        intact = b'untouched replacement'
        neighbor.write_bytes(intact)
        watch.symlink_to(held)
        replacement.symlink_to(neighbor)
        fd = held.stat()
        target = held if name == 'held' else neighbor
        env = os.environ | {'DYLD_INSERT_LIBRARIES':str(library), 'VIVE_IO_SCHEDULE':'input',
                            'VIVE_IO_WATCH':str(watch), 'VIVE_IO_REPLACEMENT':str(replacement)}
        result = run(command_line(app,watch,target,4),env=env)
        assert f'IO_OPEN {fd.st_dev} {fd.st_ino}'.encode() in result.stderr, result.stderr
        assert watch.samefile(neighbor) and held.read_bytes() == data
        assert result.returncode == int(name == 'held'), result.stderr
        if name == 'held':
            assert neighbor.read_bytes() == intact
        else:
            compare(stock,target,reference,4)
        rows.append({'target':name, 'status':result.returncode, 'held_bytes':len(data),
                     'output_bytes':target.stat().st_size})
    return rows


def ordinals(app, source, tmp):
    rows = {}
    for site in ('frame_new:2','frame_free:1','frame_unref:2','frame_free:99'):
        env = os.environ | {'VIVE_ENCODE_TRACE':'1', 'VIVE_ENCODE_FAIL':site}
        result = run(command_line(app,source,tmp/'out.mkv',4),env=env)
        count = sum(line.startswith(b'VIVE_ENCODE reject') for line in result.stderr.splitlines())
        expected = 0 if site.endswith(':99') else 1
        assert (count,result.returncode) == (expected,expected), (site,result.stderr)
        rows[site] = {'rejections':count, 'status':result.returncode}
    return rows


def check(args, tmp):
    stock = args.stock_build
    if args.fixtures:
        inputs = [args.fixtures/f'source-{n}.mkv' for n in (29,3)]
        reference = args.fixtures/'cap-4-direct.mkv'
    else:
        table = {name:[] for name in COLUMNS}
        sources = [make_source(stock/'ffmpeg',stock/'ffprobe',tmp,n,table) for n in (29,3)]
        inputs = [row[0] for row in sources]
        reference,_ = command(stock/'ffmpeg',tmp,'cap-4',inputs[0],4,sources[0][2][0]['streams'][0],False)
    if sys.platform == 'darwin':
        library = tmp/'schedule.dylib'
        subprocess.run([os.environ.get('CC','cc'),'-dynamiclib',PORT/'results/io/acquisition/schedule.c',
                        '-o',library],check=True)
    result = {'commands':{}, 'join':{}}
    for profile in ('public','public-sanitized','diagnostic','diagnostic-sanitized'):
        dest = tmp/profile
        dest.mkdir()
        app_build = args.profiles/profile
        if profile.startswith('diagnostic'):
            result['commands'][profile] = ordinals(app_build/'vive-ffmpeg',inputs[0],dest)
            continue
        options = dict(sanitize=profile.endswith('sanitized'))
        exe = probe(dest,args.ffmpeg_build,app_build,args.host_source,**options)
        rows = {'concurrent':concurrent(exe,inputs,args.serial_app,stock,dest)}
        if sys.platform == 'darwin':
            rows['retarget'] = retarget(app_build/'vive-ffmpeg',inputs[0],reference,stock,dest,library)
        result['commands'][profile] = rows
        exe = probe(dest,args.ffmpeg_build,app_build,args.host_source,failed_join=True,**options)
        join = run([exe,inputs[0],dest/'join.mkv'])
        assert not join.returncode and b'join decoder worker' in join.stderr, (join.stdout,join.stderr)
        result['join'][profile] = join.stdout.decode().strip()
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('profiles','ffmpeg-build','stock-build','serial-app'):
        parser.add_argument('--'+arg,type=lambda path:Path(path).resolve(),required=True)
    parser.add_argument('--fixtures',type=lambda path:Path(path).resolve(),help='existing recode stock-check work directory')
    parser.add_argument('--host-source',type=lambda path:Path(path).resolve(),default=PORT)
    parser.add_argument('--report',type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix='vive-parallel-host-') as work:
        result = json.dumps(check(args,Path(work)),indent=2)+'\n'
    if args.report:
        args.report.write_text(result)
    else:
        print(result,end='')
