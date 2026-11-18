"""Compare FFmpeg's ID3v2 extra record APIs and public media demuxing."""
import argparse
from collections import Counter
import filecmp
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0,str(ROOT))
from ports.ffmpeg.avformat.id3.extras.build import ENTRIES, objects
from ports.ffmpeg.avformat.id3.extras.fixtures import cases, embedded
from ports.ffmpeg.upstream.avclient import compile_command, make_command
from ports.ffmpeg.upstream.avcodec_client import compile_unit_probe

SOURCE = 'libavformat/id3v2.c'


def build(args):
    work, ff = args.work.resolve(), args.stock.resolve()
    units = objects(work,args.native,args.cc,args.runtime,emitted=args.emitted)
    archive = work/'libvive_id3_extra.a'
    subprocess.run(['ar','rcs',archive,*units],check=True)
    stock = (ff/'src').resolve()
    compile_args, source_arg = compile_command(ff, SOURCE)
    link = make_command(ff,'ffprobe_g','-W','libavformat/libavformat.a')
    for selected in (False,True):
        target = work/('checked' if selected else 'reference')
        (target/'libavformat').mkdir(parents=True,exist_ok=True)
        source = target/SOURCE
        shutil.copyfile(stock/SOURCE,source)
        if selected:
            subprocess.run(['patch','-s','-p1','-i',HERE/'registration.patch'],cwd=target,check=True)
        (target/'config.h').write_text((ff/'config.h').read_text()+'\n#define CONFIG_LIBVIVE_ID3 '+str(int(selected))+'\n')
        shutil.copyfile(source,target/'id3_extra_under_test.c')
        def compile_unit(c, name):
            cmd = list(compile_args)
            cmd[cmd.index(source_arg)] = c
            unit = target/(name+'.o')
            cmd[cmd.index('-o')+1] = unit
            if '-MF' in cmd: cmd[cmd.index('-MF')+1] = target/(name+'.d')
            cmd[1:1] = ['-I',target,'-I',work/'include','-I',stock/'libavformat']
            if args.unsigned_char: cmd.insert(1,'-funsigned-char')
            subprocess.run(cmd,cwd=ff,check=True)
            return unit
        provider = compile_unit(source,'provider')
        nm = subprocess.check_output(['nm','-u',provider],text=True)
        imports = {line.split()[-1].lstrip('_') for line in nm.splitlines() if line.split()}
        checked_roots = {symbol for symbol in imports if symbol.startswith('vive_id3_extra_')}
        assert checked_roots == ({'vive_'+n for n in ENTRIES} if selected else set()), checked_roots
        direct = compile_unit(HERE/'probe.c','direct')
        for name,unit in [('probe',direct),('ffprobe',provider)]:
            cmd = [x for x in link if name=='ffprobe' or not x.endswith('.o')]
            cmd[cmd.index('-o')+1] = target/name
            index = cmd.index('-o')
            cmd[index:index] = [unit, *([archive] if selected else [])]
            subprocess.run(cmd,cwd=ff,check=True)
        yield target


def registered(args):
    targets = []
    for name, build_dir in (("reference", args.stock), ("checked", args.vive)):
        work = args.work.resolve() / name
        work.mkdir(exist_ok=True, parents=True)
        compile_unit_probe(build_dir, SOURCE, HERE / "probe.c", work / "probe")
        targets.append(work)
    return targets


def run(args):
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    reference, checked = registered(args) if args.vive else build(args)
    products = (args.stock.resolve(), args.vive.resolve()) if args.vive else (reference, checked)
    rows = list(cases())
    input_file = work/'cases.bin'
    input_file.write_bytes(b''.join(body for _,body in rows))
    logs=[]
    for target in (reference,checked):
        with (target/'actual.bin').open('wb') as out:
            result = subprocess.run([target/'probe',input_file,target/'index'],stdout=out,stderr=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError((target,result.returncode,result.stderr.decode(errors='replace')))
        logs.append(result.stderr)
    indexes=[[0,*map(int,(t/'index').read_text().splitlines())] for t in (reference,checked)]
    if not filecmp.cmp(reference/'actual.bin',checked/'actual.bin',shallow=False):
        with (reference/'actual.bin').open('rb') as a, (checked/'actual.bin').open('rb') as b:
            for i,(label,_) in enumerate(rows):
                pair = [f.read(ind[i+1]-ind[i]) for f,ind in zip((a,b),indexes)]
                if pair[0] != pair[1]:
                    for target,data in zip((reference,checked),pair): (target/'mismatch.bin').write_bytes(data)
                    raise ValueError((i,label,*map(len,pair)))
    assert logs[0]==logs[1], logs
    totals = {k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',logs[0].decode())}
    print('extra records',totals,flush=True)
    assert totals['cases']==len(rows) and all(totals[k] for k in
           ('geob','apic','chap','priv','errors','warnings','private_failures','picture_failures','chapter_copy_failures'))
    media=Counter()
    for sample in sorted(args.samples.glob('mpeg*.mp3')):
        for version in (2,3,4):
            path=work/(sample.stem+f'-id3v2.{version}.mp3')
            path.write_bytes(embedded(version)+sample.read_bytes())
            params=['-v','error','-show_streams','-show_chapters','-show_format','-show_packets','-show_data','-of','json',path]
            runs=[subprocess.run([t/'ffprobe',*params],capture_output=True,check=True) for t in products]
            def normalize(data):
                return re.sub(rb' @ 0x[0-9a-fA-F]+\]',b' @ <ptr>]',data)
            assert runs[0].stdout == runs[1].stdout and normalize(runs[0].stderr)==normalize(runs[1].stderr),path
            info=json.loads(runs[0].stdout)
            covers=[s for s in info['streams'] if s['disposition']['attached_pic']]
            assert len(covers)==(1 if version==2 else 2) and all(c['codec_name']=='png' for c in covers),path
            assert len(info['chapters'])==(0 if version==2 else 2),path
            media.update(inputs=1,streams=len(info['streams']),pictures=len(covers),
                         chapters=len(info['chapters']),packets=len(info['packets']),
                         packet_bytes=sum(int(p['size']) for p in info['packets']))
    assert media['inputs'],args.samples
    result={'direct':totals,'public_ffprobe':dict(media)}
    (work/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--vive', type=Path, help='test the matching registered build')
    parser.add_argument('--stock',type=Path,required=True)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--samples',type=Path,required=True)
    parser.add_argument('--native',type=Path,default=ROOT/'core/.lake/build/bin/nativeC')
    parser.add_argument('--runtime',type=Path,default=ROOT/'core/runtime')
    parser.add_argument('--emitted',type=Path)
    parser.add_argument('--cc',default='cc')
    parser.add_argument('--unsigned-char',action='store_true',help='compile the FFmpeg readers with unsigned char')
    run(parser.parse_args())
