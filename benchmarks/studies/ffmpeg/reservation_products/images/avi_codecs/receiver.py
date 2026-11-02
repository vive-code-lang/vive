"""Original registered AVI receive intervals and complete decoded file/stdin planes."""
from functools import partial
from pathlib import Path
import importlib.util
import json
import subprocess
import sys

from model import Job
from reservation_products import studies
from registered import exact
from reservation_products.images.download import fetch

HERE = Path(__file__).resolve().parent


def octets(dump):
    return b''.join(bytes.fromhex(line.split(':',1)[1][1:40]) for line in dump.splitlines() if line)


def movie(study,products,work,actors,key,case):
    spec = importlib.util.spec_from_file_location('avi_independent_'+study.manifest['codec'],studies()[study.manifest.get('receiver_source',study.id)].directory/'pixels.py')
    oracle = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oracle)
    relative = case['sample']
    media = products.inputs.get('media',products.cache/'historical/samples')
    film = products.inputs.get(key,media/relative)
    if not film.is_file():
        fetch(film,'https://fate-suite.ffmpeg.org/'+relative)
    probe = products.inputs.get('probe',next(iter(actors.values())).with_name('ffprobe'))
    info = json.loads(subprocess.check_output([probe,'-v','error','-threads','1','-select_streams','v:0','-show_streams',
                   '-show_packets','-show_data','-show_entries','stream=codec_name,width,height,pix_fmt,extradata:packet=size,data',
                   '-of','json',film]))
    stream, = info['streams']
    name,width,height,fmt = study.manifest['codec'],case['width'],case['height'],case['format']
    if (stream['codec_name'],stream['width'],stream['height'],stream['pix_fmt']) != (name,width,height,fmt):
        raise ValueError(f'{film} has an unexpected original AVI stream')
    packets = [octets(p['data']) for p in info['packets']]
    if len(packets)!=case['frames'] or [len(p)for p in packets]!=[int(p['size'])for p in info['packets']]:
        raise ValueError(f'{film} has an unexpected packet history')
    if name=='loco':
        extra = octets(stream['extradata'])
        image = b''.join(oracle.pixels(p,extra,width,height)[0] for p in packets)
    else:
        image = b''.join(oracle.decode(p,width,height) for p in packets)
    if len(image)!=case['bytes']:
        raise ValueError(f'{film} did not yield every active original plane')
    source, golden = work/(key+'.packets'),work/(key+'.golden')
    source.write_bytes(b''.join(packets))
    golden.write_bytes(image)
    return film,source,golden,image


def loco_history(expected,path):
    observed = json.loads(path.read_text())
    values = {key:observed[key] for key in expected}
    if values!=expected:
        raise ValueError(f'{path.name} has an unexpected LOCO frame history')
    return values


def jobs(study,products,work):
    actors = {arm:study.exe(products,arm)for arm in study.manifest['arms']}
    result = []
    for key,case in study.manifest['cases'].items():
        film,source,golden,image = movie(study,products,work,actors,key,case)
        if study.manifest.get('markers'):
            spec = importlib.util.spec_from_file_location('vcr1_registered_markers',study.directory/'markers.py')
            marker = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(marker)
            marker.qualify(study,actors,case,film,source,image,work)
        for cohort,roles in study.manifest['comparisons'].items():
            chosen = {arm:exe for arm,exe in actors.items() if arm.split('-',1)[1] in roles}
            prefix = key+'-'
            if len(study.manifest['comparisons'])>1:
                prefix = cohort+'-'+(key+'-' if len(study.manifest['cases'])>1 else '')
            loops,frames = case['passes'],case['frames']
            if study.manifest['codec']=='loco':
                expected = dict(packets=frames,frames=frames,bytes=len(image),repeat=loops)
                commands = {a:[exe.with_name('resident'),film,golden,loops,'clock']for a,exe in chosen.items()}
                proofs = {a:[*cmd[:-1],'proof']for a,cmd in commands.items()}
                result.append(Job(prefix+'resident',commands,partial(loco_history,expected),frames*loops,'decoded frame',
                                  inner_timer=lambda p:{'operation_ns':json.loads(p.read_text())['elapsed_ns']},qualification=proofs))
            else:
                outputs = {a:work/(prefix+a+'.resident.raw')for a in chosen}
                commands = {a:[sys.executable,HERE/'observe.py','resident',outputs[a],golden,exe.with_name('resident'),loops,source]
                            for a,exe in chosen.items()}
                result.append(Job(prefix+'resident',commands,partial(exact,image),frames*loops,'decoded frame',
                                  inner_timer=lambda p:json.loads(p.read_text()),output_files=outputs))
            for transport in ('file','stdin'):
                feed = film if transport=='file' else 'pipe:0'
                args = ['-nostdin','-v','error','-threads','1','-f','avi','-i',feed,'-map','0:v:0','-an','-fps_mode','passthrough',
                        '-threads','1','-c:v','rawvideo','-pix_fmt',case['format'],'-f','rawvideo','pipe:1']
                commands = {a:[exe,*args]for a,exe in chosen.items()}
                result.append(Job(prefix+transport,commands,partial(exact,image),1,'complete FFmpeg command',
                                  stdin_files={a:film for a in chosen} if transport=='stdin' else None))
            if cohort in study.manifest.get('loco_profiles',{}):
                mode = study.manifest['loco_profiles'][cohort]
                label = prefix+'guest-'+mode
                guest = {a:[sys.executable,HERE/'loco_guest.py',mode,work/(label+'-'+a+'.cg'),
                            work/(label+'-'+a+'.bodies.json'),exe.with_name('profile-resident'),film,golden,1,'proof']
                         for a,exe in chosen.items()}
                proofs = {a:[exe.with_name('resident'),film,golden,1,'proof'] for a,exe in chosen.items()}
                expected = dict(packets=frames,frames=frames,bytes=len(image),repeat=1)
                result.append(Job(label,guest,partial(loco_history,expected),frames,'decoded frame',qualification=proofs,
                                  inner_timer=lambda p:json.loads(p.read_text())))
            for symbol in study.manifest.get('guest_symbols',{}).get(cohort,[]):
                label = prefix+'guest-'+symbol
                roles = study.manifest.get('guest_arms',{}).get(symbol)
                guests = chosen if roles is None else {a:exe for a,exe in chosen.items() if a.split('-',1)[1] in roles}
                outputs = {a:work/(label+'-'+a+'.raw') for a in guests}
                commands = {a:[sys.executable,HERE/'observe.py',symbol,outputs[a],golden,exe.with_name('profile-resident'),'1',source]
                            for a,exe in guests.items()}
                proofs = {a:[exe.with_name('resident'),'1',source] for a,exe in guests.items()}
                result.append(Job(label,commands,partial(exact,image),frames,'source video frame',
                                  inner_timer=lambda p:json.loads(p.read_text()),qualification=proofs))
    return result
