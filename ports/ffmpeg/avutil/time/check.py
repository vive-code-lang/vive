"""Compare checked timestamp arithmetic with FFmpeg n8.1.1 and physical Matroska clocks."""
import argparse
from fractions import Fraction
import json
import os
import platform
from pathlib import Path
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CACHE = ROOT / '.research-cache/ffmpeg'
FFMPEG = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
READER = 'bbbe3e31717bf8e7e0c6c1416272a22656a6a415'
EXPORTS = ('av_rescale_rnd', 'av_rescale_q_rnd', 'av_compare_ts', 'av_add_stable', 'av_rescale_delta')


def check_command(args, *, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, check=True).stdout


def build(out, native, runtime, headers, stock, sanitize):
    out.mkdir(parents=True, exist_ok=True)
    generated = []
    for name in EXPORTS:
        path = out / (name + '.c')
        path.write_bytes(check_command([native, 'export', HERE / 'time.vive', name, 'vive_'+name]))
        generated.append(path)
    exe = out / 'time-check'
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'] if sanitize else []
    subprocess.run([os.environ.get('CC','cc'), '-std=c11', '-O2', *flags, '-I',runtime, '-I',stock, '-I',headers,
                    HERE/'check.c', *generated, stock/'libavutil/libavutil.a', '-lm', '-o',exe], check=True)
    return exe


def reader_sources(work):
    archive = work/'reader.tar'
    subprocess.run(['git','-C',ROOT,'archive','--output',archive,READER,'ports/ffmpeg/matroska',
                    ':(glob)ports/ffmpeg/**/*.py'],check=True)
    tree = work/'reader-source'
    with tarfile.open(archive) as f:
        f.extractall(tree, filter='data')
    return tree/'ports/ffmpeg'


def signed(word):
    return word - (1 << 64) if word >> 63 else word


def packet_check(checker, model, app, ffprobe, source, kind):
    checked = model.run_probe(app, source)
    physical = json.loads(check_command([ffprobe,'-v','error','-fflags','+noparse+nofillin','-show_entries',
                          'stream=index,time_base,codec_type,sample_rate,channels:packet=stream_index,pts,duration,pos',
                          '-of','json',source]))
    tracks = checked['track']
    if len(tracks)!=len(physical['streams']) or len(checked['packet'])!=len(physical['packets']):
        raise ValueError(f'{source.name}: track or physical packet count')
    timebase = Fraction(checked['header'][0][3], 1000000000)
    for index,stream in enumerate(physical['streams']):
        if stream['index']!=index or Fraction(stream['time_base'])!=timebase:
            raise ValueError(f'{source.name}: track {index} time base')
    rows=[]
    missing=reordered=audio_samples=0
    last={}
    first_pts={}
    for row,expected in zip(checked['packet'],physical['packets']):
        index=expected['stream_index']; stream=physical['streams'][index]
        number,pts,at,size,duration=row[3],signed(row[4]),row[6],row[8],row[10]
        if (number,pts,at,duration)!=(tracks[index][1],int(expected.get('pts',-(1<<63))),int(expected['pos']),int(expected.get('duration',0))):
            raise ValueError(f'{source.name}: timestamp, duration or wire position for {expected}')
        if stream['codec_type']=='audio':
            rate=int(stream['sample_rate']); samples,tail=divmod(size,2*int(stream['channels']))
            if tail: raise ValueError(f'{source.name}: partial PCM sample')
            audio_samples+=samples
        else:
            rate=90000
            tick_duration=duration*timebase*rate
            samples=(2*tick_duration.numerator+tick_duration.denominator)//(2*tick_duration.denominator)
        if pts==-(1<<63): missing+=1
        else:
            first_pts.setdefault(stream['codec_type'],pts)
            if stream['codec_type']=='video' and index in last and pts<last[index]: reordered+=1
            last[index]=pts
        rows.append(f'{index} {timebase.numerator} {timebase.denominator} {pts} {duration} {rate} {samples}')
    diffs=json.loads(check_command([checker,'packets'],data=('\n'.join(rows)+'\n').encode()))
    return dict(fixture=source.name,kind=kind,physical_packets=len(rows),time_base=str(timebase),
                first_pts=first_pts,missing_pts=missing,backward_video_pts=reordered,pcm_samples=audio_samples,
                calls={key:diffs[key] for key in ('rational','compare','stable','delta')})


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,default=CACHE/'avutil-time/replay')
    p.add_argument('--native-c',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    p.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    p.add_argument('--ffmpeg-source',type=Path,default=CACHE/('FFmpeg-'+FFMPEG))
    p.add_argument('--stock-build',type=Path,default=CACHE/'vive-media-img2dec-close-builtin/stock')
    p.add_argument('--compiler-revision',help='revision of the nativeC binary and runtime supplied by the caller')
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--chains',action='store_true',help='run the separate repeated stable-add qualification')
    p.add_argument('--report',type=Path)
    a=p.parse_args(); work=a.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    native=a.native_c.resolve(); runtime=a.runtime.resolve(); stock=a.stock_build.resolve(); headers=a.ffmpeg_source.resolve()
    exe=build(work/'build',native,runtime,headers,stock,a.sanitize)
    if a.chains:
        report=json.loads(check_command([exe,'stable-chains']))
        report.update(source_revision='9f042a44311ed940436730e73c0890881e511426',
                      ffmpeg_revision=FFMPEG,compiler_revision=a.compiler_revision,
                      sanitized_generated_code=a.sanitize)
        data=json.dumps(report,indent=2)+'\n'
        if a.report: a.report.write_text(data)
        else: print(data,end='')
        return
    numeric=json.loads(check_command([exe]))
    if numeric['ffmpeg']!='8.1.1': raise ValueError(numeric['ffmpeg'])
    media=reader_sources(work)
    sys.path.insert(0,str(media))
    from matroska import check as model
    from matroska import build as builder
    # Reuse the actual checked reader and its pinned fixture generators.
    app=builder.build(work/'mkv-probe',native,runtime,sanitize=a.sanitize)
    ffmpeg=stock/'ffmpeg'; ffprobe=stock/'ffprobe'
    fixtures=work/'fixtures'; fixtures.mkdir(exist_ok=True)
    cases=[]
    for name,settings in model.CASES.items():
        source,_=model.make_input(ffmpeg,fixtures,name,*settings)
        cases.append((source,'FFmpeg MPEG-4/PCM'))
    reference=model.probe(ffprobe,cases[-1][0],nofill=True)
    laces=model.laced_files(fixtures,reference)
    for name in ('fixed_fractional_default','ebml_no_packet_clock','xiph_255_continuations'):
        cases.append((laces[name][0],'authored Matroska lacing'))
    records=[packet_check(exe,model,app,ffprobe,path,kind) for path,kind in cases]
    if not any(r['missing_pts'] for r in records) or not any(r['backward_video_pts'] for r in records):
        raise ValueError('missing sentinel or reordered packet witness')
    report=dict(ffmpeg_revision=FFMPEG,ffmpeg_cli=check_command([ffmpeg,'-version']).decode().splitlines()[0],
                reader_revision=READER,compiler_revision=a.compiler_revision,
                host=f'{platform.system()} {platform.release()} {platform.machine()}',
                stock_compiler=next(line.split('=',1)[1] for line in (stock/'ffbuild/config.mak').read_text().splitlines()
                                    if line.startswith('CC_IDENT=')),
                compiler=check_command([os.environ.get('CC','cc'),'--version']).decode().splitlines()[0],
                sanitized_generated_code=a.sanitize,numeric=numeric,media=records)
    data=json.dumps(report,indent=2)+'\n'
    if a.report: a.report.write_text(data)
    else: print(data,end='')


if __name__=='__main__':
    main()
