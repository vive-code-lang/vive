"""Prepare real native encoder packets and identify the pinned FATE streams."""
from pathlib import Path
import argparse
import json
import subprocess

PCM = ('alaw','f32be','f32le','f64be','f64le','s16be','s24be','s24le','s32be','s32le',
       's8','u16be','u16le','u24be','u24le','u32be','u32le','u8','vidc')
ORIGINAL = {
    'cavsvideo': ('cavs/bunny.mp4','',{}),
    'dirac': ('dirac/vts.profile-main.drc','dirac',{}),
    'dnxhd': ('dnxhd/dnxhr_cid1274.dnxhr','dnxhd',{}),
    'dts': ('dts/dcadec-suite/core_51_24_48_768_0.dtshd','dts',{}),
    'evc': ('evc/akiyo_cif.evc','evc',{}),
    'g723_1': ('g723_1/pathd63p.tco','g723_1',{}),
    'gsm': ('gsm/sample-gsm-8000.mov','',{}),
    'vc1': ('vc1/SA10091.vc1','vc1',{}),
}


def prepare(stock, system, samples, work, extra):
    work.mkdir(exist_ok=True,parents=True)
    recording=samples/'audio-reference/luckynight_2ch_44kHz_s16.wav'
    cases={}
    def generated(name,codec,exe,frequency,channels,settings=(),mux=None,demux=None,options=None):
        dest=work/(name+'.raw')
        args=list(map(str,[exe,'-y','-nostdin','-v','error','-i',recording,'-map','0:a:0','-t','0.5',
                           '-ar',frequency,'-ac',channels,'-threads','1','-c:a',codec,*settings,'-f',mux or name,dest]))
        p=subprocess.run(args,capture_output=True)
        if p.returncode:raise RuntimeError((name,p.stderr.decode()))
        cases[name]=dict(path=str(dest),demux=demux or name,options=options or {},encoder=str(exe),
                         encoding=codec,source=str(recording),encode_command=args)
    for name in PCM:
        generated(name,'pcm_'+name,stock,16000,2,options={'sample_rate':'16000','ch_layout':'stereo'})
    for name in ('aptx','aptx_hd'):
        generated(name,name,stock,48000,2)
    generated('dfpwm','dfpwm',stock,48000,1,options={'sample_rate':'48000','ch_layout':'mono'})
    for name in ('g726','g726le'):
        generated(name,name,stock,8000,1,['-b:a','32k'],options={'code_size':'4','sample_rate':'8000'})
    generated('codec2raw','libcodec2',system,8000,1,['-mode','3200'],mux='codec2',demux='codec2')
    for name,(rel,fmt,opts) in ORIGINAL.items():
        dest=samples/rel
        if not dest.is_file(): raise FileNotFoundError(dest)
        cases[name]=dict(path=str(dest),demux=fmt,options=opts,source=rel)
    for name,path in extra.items():
        if path:
            container = path.suffix.lower() == '.mkv'
            cases[name] = dict(path=str(path.resolve()), demux='matroska' if container else name,
                               options={}, source=str(path))
    # Odd-width RGB frames exercise the registered rawvideo packet writer directly.
    video = work / 'rawvideo.rgb'
    frame_bytes = 13 * 7 * 3
    video.write_bytes(bytes((index * 73 + (index // frame_bytes) * 37) & 255
                            for index in range(frame_bytes * 5)))
    cases['rawvideo'] = dict(path=str(video.resolve()), demux='rawvideo',
                            options={'video_size': '13x7', 'pixel_format': 'rgb24', 'framerate': '19'},
                            source='five packed RGB frames')
    for name in ('h261', 'mjpeg'):
        encoded = work / ('motion.' + name)
        args = [stock, '-nostdin', '-v', 'error', '-y', '-f', 'rawvideo', '-video_size', '13x7',
                '-pixel_format', 'rgb24', '-framerate', '25', '-i', video, '-vf', 'scale=176:144',
                '-threads:v', '1', '-c:v', name, '-f', name, encoded]
        subprocess.run(args, check=True)
        cases[name] = dict(path=str(encoded.resolve()), demux=name, options={}, source=str(video),
                           encode_command=list(map(str, args)))
    (work/'cases.json').write_text(json.dumps(cases,indent=2)+'\n')
    return cases


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for s in ('stock','system','samples','work'):p.add_argument('--'+s,type=Path,required=True)
    for s in ('avs2','avs3'):p.add_argument('--'+s,type=Path)
    a=p.parse_args()
    cases=prepare(a.stock,a.system,a.samples,a.work,{'avs2':a.avs2,'avs3':a.avs3})
    print(len(cases),sorted(cases))
