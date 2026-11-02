"""Count the original FFplay thread, FrameQueue, audio and texture events."""
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ORIGINAL = json.loads((ROOT/'fixtures/original-outputs.json').read_text())


def verify(data, expected, label):
    if len(data) != expected['bytes'] or hashlib.sha256(data).hexdigest() != expected['sha256']:
        raise ValueError(f'{label} differs from the complete original {expected["bytes"]}-byte output')


def run(program, mode, event, argv, directory, env, stdin=None):
    cmd=[program,*argv]
    if mode=='measure':
        function={'pump-audio':'audio_thread','pump-video':'video_thread','picture-front':'video_refresh',
                  'audio-callback':'sdl_audio_callback'}.get(event)
        options=['--toggle-collect='+function] if function else []
        if event.startswith(('pump-','subtitle-retirement')) or event=='spectrum-column':
            options.append('--separate-threads=yes')
        cmd=['valgrind','--quiet','--tool=callgrind','--collect-atstart=no','--cache-sim=no','--branch-sim=no',
             '--callgrind-out-file='+str(directory/'cg.%p'),*options,*cmd]
    (directory/'argv.json').write_text(json.dumps([str(a) for a in cmd],indent=2)+'\n')
    child=subprocess.run(cmd,env=env,cwd=directory,input=stdin,capture_output=True)
    (directory/'stderr').write_bytes(child.stderr)
    if child.returncode: raise RuntimeError(f'{event} exited {child.returncode}: '+child.stderr[-700:].decode(errors='replace'))
    return child.stdout


def device(env,directory,observer):
    env.update(LD_PRELOAD=str(observer),S25_LOG=str(directory/'sdl.tsv'),S25_PCM=str(directory/'device.s16'),
               S25_RGBA=str(directory/'screen.rgba'))


def pump(event, directory):
    gold=ORIGINAL['pump']
    if event=='pump-audio':
        raw=(directory/'device.s16').read_bytes()
        frames=list(struct.iter_unpack('<hh',raw))
        active=[value for value in frames if value!=(0,0)]
        groups=[(zero,len(list(values))) for zero,values in itertools.groupby(frames,key=lambda v:v==(0,0))]
        if sum(not zero for zero,_ in groups)!=1 or len(active) not in (gold['audio_observed_active_frames'],gold['audio_reference']['bytes']//4):
            raise ValueError(f'unexpected FFplay device history {groups}')
        expected=b''.join(struct.pack('<hh',(i%24000*67+31)%15001+1,-((i%24000*73+17)%15001+1)) for i in range(len(active)))
        if b''.join(struct.pack('<hh',*frame) for frame in active)!=expected:
            raise ValueError('FFplay changed a stereo PCM frame')
        return expected[:4*gold['audio_observed_active_frames']], {'device_bytes':len(raw),'active_sample_frames':len(active)}
    raw=(directory/'screen.rgba').read_bytes();size=gold['video_frame_bytes']
    if len(raw)%size: raise ValueError('partial FFplay rendered frame')
    frames=[raw[i:i+size]for i in range(0,len(raw),size)]
    sequence=[key for key,_ in itertools.groupby(frames)]
    if [hashlib.sha256(frame).hexdigest() for frame in sequence]!=gold['video_distinct_frames']:
        raise ValueError('FFplay changed the complete rendered film')
    return b''.join(sequence), {'device_bytes':len(raw),'rendered_frames':len(frames),'distinct_transitions':len(sequence)}


def main():
    mode,event,role,program,observer,fixture,work=sys.argv[1:];work=Path(work);work.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work,prefix=mode+'-') as tmp:
        d=Path(tmp);env=dict(os.environ)
        if event.startswith('pump-'):
            device(env,d,observer)
            options=['-nodisp','-vn','-af','asetnsamples=n=256:p=0'] if event=='pump-audio' else ['-an','-vf','fps=16']
            args=['-hide_banner','-v','error','-nostats','-autoexit','-noframedrop','-cpuflags','0','-threads','1',
                  '-filter_threads','1',*options,fixture]
            run(program,mode,event,args,d,env);output,info=pump(event,d)
        elif event=='picture-front':
            trace=run(program,mode,event,['--picture-front',d/'presented.rgba'],d,env)
            output=(d/'presented.rgba').read_bytes();kind='guest' if mode=='measure' else 'ordinary'
            verify(trace,ORIGINAL['front'][kind+'_trace'],'FFplay picture-front trace')
            verify(output,ORIGINAL['front'][kind+'_pixels'],'FFplay picture-front pixels')
            info={'cases':sum(l.startswith(b'case\t')for l in trace.splitlines()),'refreshes':sum(l.startswith(b'state\t')for l in trace.splitlines()),'rendered_bytes':len(output)}
        elif event=='audio-callback':
            env.update(S33_LOG=str(d/'audio.tsv'),S33_RAW=str(d/'audio.s16'))
            run(program,mode,event,['--audio-callback'],d,env)
            trace=(d/'audio.tsv').read_bytes();output=(d/'audio.s16').read_bytes()
            verify(trace,ORIGINAL['callback'][('guest' if mode=='measure' else 'ordinary')+'_trace'],'SDL audio state trace')
            verify(output,ORIGINAL['callback'][('guest' if mode=='measure' else 'ordinary')+'_pcm'],'SDL PCM')
            info={'callbacks':sum(l.startswith(b'probe\t')for l in trace.splitlines()),'device_bytes':len(output)}
        elif event.startswith('visual-'):
            family=event.removeprefix('visual-')
            rows=json.loads(gzip.decompress((ROOT/'fixtures/visual-clock-rows.json.gz').read_bytes()))[family]
            data=('\n'.join(rows['input'])+'\n').encode()
            if mode=='measure':env['S36_COUNT']='1'
            output=run(program,mode,event,[],d,env,data)
            actual=[line.split() for line in output.decode().splitlines()]
            labels=[line.split()[0] for line in rows['input']]
            expected=rows['physical'] if mode=='proof' else rows['guest'][role]
            if [r[0] for r in actual]!=labels or [r[1:] for r in actual]!=expected:
                raise ValueError(f'{event} differs from the original {len(labels)} complete clock states')
            (d/'clock-rows.tsv').write_bytes(output)
            info={'clock_states':len(actual),'presented':sum(int(r[2])for r in actual),
                  'guest_rows_different_from_native':sum(a!=b for a,b in zip(rows['guest'][role],rows['physical']))}
        elif event.startswith('subtitle-retirement'):
            args=['-nostats','-hide_banner','-v','error','-autoexit','-noframedrop','-threads','1','-filter_threads','1',
                  '-x','193','-y','109','-sync','video','-showmode','video',fixture]
            run(program,mode,event,args,d,env)
            witness=(d/'counted.tsv').read_bytes()
            if witness!=b'2\t2\t2\t1156\t67\t7680\t123\t63\t7680\n':
                raise ValueError('subtitle retirement differs in locks, clear regions, pitches or unlocks')
            size=(1156*67+123*63)*4
            if mode=='proof':
                cleared=(d/'cleared.bgra').read_bytes()
                if cleared!=bytes(size):raise ValueError('SDL subtitle texture retains visible pixels')
                decoded=(d/'decoded.indices').read_bytes()
                if len(decoded)!=size//4:raise ValueError('decoded PGS rectangles have incomplete planes')
                if event=='subtitle-retirement-synthetic':
                    expected=b''.join(bytes([1+(y//8+index)%2])*(w//2)+bytes([2-(y//8+index)%2])*(w-w//2)
                                      for index,(w,h) in enumerate(((1156,67),(123,63))) for y in range(h))
                    if decoded!=expected:raise ValueError('synthetic PGS pixels differ from the drawn pattern')
                output=witness+decoded+cleared
            info={'rectangles':2,'locks':2,'unlocks':2,'visible_bytes':size,'texture_pitch':7680}
        else:
            device(env,d,observer);tape=d/'calibration.f32';tape.write_bytes(gzip.decompress((ROOT/'fixtures/rdft-24-stereo-f32.gz').read_bytes()))
            env.update(S34_TAPE=str(tape),S34_DIR=str(d),S34_FREQ='64',S34_LIMIT='24',S34_BINS='1')
            if mode=='measure':env['S34_CALLGRIND']='1'
            args=['-hide_banner','-v','info','-nostats','-autoexit','-noframedrop','-threads','1','-filter_threads','1',
                  '-x','77','-y','64','-showmode','rdft','-af','ashowinfo','-loop','0',fixture]
            run(program,mode,event,args,d,env);bins=(d/'bins.f32').read_bytes();output=(d/'columns.argb').read_bytes()
            verify(bins,ORIGINAL['spectrum']['captured_bins'],'native AVTX output tape')
            verify(output,ORIGINAL['spectrum']['columns'],'locked SDL texture columns')
            trace=(d/'trace.tsv').read_text();transforms=sum(l.startswith('transform\t')for l in trace.splitlines())
            if transforms!=48 or 'limit-quit\t24\t1' not in trace:raise ValueError('incomplete AVTX/SDL history')
            info={'transforms':transforms,'unlocked_columns':24,'bin_bytes':len(bins),'pixel_bytes':len(output)}
        if mode=='measure':
            profiles = {}
            for path in sorted(d.glob('cg.*')):
                profile=path.read_text()
                if event.startswith('subtitle-retirement') and 'FFplay first physical PGS retirement' not in profile:
                    continue
                total = re.search(r'^totals:\s*(\d+)',profile,re.M)
                if total:
                    profiles[path.name] = int(total[1])
            positive = [n for n in profiles.values() if n]
            if not positive or (event=='spectrum-column' or event.startswith('subtitle-retirement')) and len(positive)!=1:
                raise ValueError(f'unexpected marked threads {profiles}')
            info.update(guest_instructions=sum(positive),profiled_threads=len(profiles),marked_threads=len(positive),
                        thread_instruction_counts=list(profiles.values()))
            first = work/'first-guest'
            if not first.exists():
                first.mkdir()
                for path in d.iterdir():
                    if path.is_file() and path.stat().st_size and path.name!='calibration.f32':
                        shutil.copyfile(path,first/path.name)
            print(json.dumps(info))
        else:
            if event.startswith('subtitle-retirement'):
                proof=work/'first-proof'
                if not proof.exists():
                    proof.mkdir()
                    for name in ('argv.json','counted.tsv','decoded.indices','cleared.bgra'):
                        shutil.copyfile(d/name,proof/name)
            sys.stdout.buffer.write(output)
        (work/(mode+'.json')).write_text(json.dumps(info,indent=2)+'\n')


if __name__=='__main__':main()
