"""Prepare independent dense pixels and packet wires for the original AVI codec operations."""
from functools import partial
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

from model import Job
from registered import exact
from reservation_products import studies
from reservation_products.images.avi_codecs.receiver import octets
from reservation_products.images.download import fetch

HERE = Path(__file__).resolve().parent


def pixels(source):
    spec = importlib.util.spec_from_file_location('registered_avi_'+source.id,source.directory/'pixels.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def inputs(study,products):
    actors = {a:study.exe(products,a) for a in study.manifest['arms']}
    probe = products.inputs.get('probe',next(iter(actors.values())).with_name('ffprobe'))
    sample = study.manifest['sample']
    film = products.inputs.get('film',products.inputs.get('media',products.cache/'historical/samples')/sample)
    if not film.is_file():
        fetch(film,'https://fate-suite.ffmpeg.org/'+sample)
    info = json.loads(subprocess.check_output([probe,'-v','error','-threads','1','-select_streams','v:0',
                      '-show_streams','-show_packets','-show_data','-show_entries','stream=width,height:packet=size,data',
                      '-of','json',film]))
    packets = [octets(r['data']) for r in info['packets']]
    if [len(p) for p in packets]!=[int(r['size']) for r in info['packets']]:
        raise ValueError('the demuxed video packet bytes do not match their declared lengths')
    return actors,film,info['streams'][0],packets


def whole_decode(exe,film,pixfmt):
    return [exe,'-nostdin','-v','error','-threads','1','-f','avi','-i',film,'-map','0:v:0','-an',
            '-fps_mode','passthrough','-threads','1','-c:v','rawvideo','-pix_fmt',pixfmt,'-f','rawvideo','pipe:1']


def whole_encode(exe,source,dither):
    return [exe,'-nostdin','-v','error','-threads','1','-f','rawvideo','-pixel_format','yuv411p','-video_size','240x180',
            '-i',source,'-map','0:v:0','-an','-frames:v','36','-threads','1','-c:v','cljr','-dither_type',dither,
            '-strict','-1','-flags','+bitexact','-fflags','+bitexact','-f','data','pipe:1']


def measured(name,kind,actors,build_command,expected,work,frames,children,stdin=None,history=None,packet_units=None,qualification_command=None):
    commands,proofs,outputs = {},{},{}
    history_file = work/(name+'-expected.json') if history else None
    if history_file:
        history_file.write_text(json.dumps(history,sort_keys=True)+'\n')
    for arm,exe in actors.items():
        target = work/(name+'-'+arm+('.history.json' if history else '.raw'))
        outputs[arm] = target
        prefix = [sys.executable,HERE/'events.py',kind,expected,target]
        args = [frames,stdin or '-',history_file or '-',*build_command(exe)]
        commands[arm] = [*prefix,children,*args]
        proof = qualification_command(exe) if qualification_command else build_command(exe)
        proofs[arm] = [*prefix,1,frames,stdin or '-',history_file or '-',*proof]
    observation = partial(exact,expected.read_bytes()) if history is None else partial(exact,(json.dumps(history,sort_keys=True)+'\n').encode())
    units = packet_units or (frames if kind!='program' else 1)
    unit = 'registered packet' if packet_units else ('registered frame' if kind!='program' else 'complete FFmpeg process')
    return Job(name,commands,observation,units,unit,
               qualification=proofs,output_files=outputs,inner_timer=lambda p:json.loads(p.read_text()))


def cljr_jobs(study,products,work):
    actors,film,stream,packets = inputs(study,products)
    width,height = stream['width'],stream['height']
    oracle = pixels(study)
    valid = [p for p in packets if len(p)>=width*height]
    refused = [len(p) for p in packets if len(p)<width*height]
    if (width,height,len(valid),len(refused))!=(240,180,36,1):
        raise ValueError('CLJR requires the original 36 complete frames and short final packet')
    frames = [oracle.decode(p,width,height) for p in valid]
    raw = work/'frames.yuv'
    raw.write_bytes(b''.join(frames))
    wire = work/'packets.bin'
    wire.write_bytes(b''.join(valid))
    strict = {}
    for arm,exe in actors.items():
        strict[arm] = {}
        for mode in ('file','pipe'):
            command = whole_decode(exe,film if mode=='file' else 'pipe:0','yuv411p')
            command.insert(1,'-xerror')
            with film.open('rb') as data:
                run = subprocess.run(command,stdin=data if mode=='pipe' else subprocess.DEVNULL,capture_output=True)
            if run.returncode!=183 or run.stdout!=raw.read_bytes():
                raise ValueError(f'{arm} changed the CLJR short-tail refusal on {mode}')
            strict[arm][mode] = dict(status=run.returncode,active_bytes=len(run.stdout),frames=36)
    (work/'cljr-qualification.json').write_text(json.dumps(dict(packets=len(packets),full_frames=36,refused_packet_bytes=refused,
             valid_packet_bytes=wire.stat().st_size,decoded_bytes=raw.stat().st_size,strict=strict),indent=2)+'\n')
    counts = json.loads(products.inputs['counts'].read_text()) if 'counts' in products.inputs else study.manifest
    loops = counts['movie_loops']
    jobs = []
    for operation in study.manifest['operations']:
        decode = operation=='decode'
        dither = 0 if decode else int(operation[-1])
        first,last = raw,raw
        if not decode:
            first = work/(operation+'-first.bin')
            first.write_bytes(b''.join(oracle.encode(frame,width,height,dither,n) for n,frame in enumerate(frames)))
            last = first
            if dither==1 and loops>1:
                last = work/(operation+'-last.bin')
                last.write_bytes(b''.join(oracle.encode(frame,width,height,dither,(loops-1)*36+n) for n,frame in enumerate(frames)))
        resident = lambda exe:[exe.with_name('resident'),'decode' if decode else 'encode',loops,dither,wire if decode else raw]
        jobs.append(measured(operation+'-resident','cljr-resident',actors,resident,last,work,36*loops,counts['children_per_arm']['resident']))
        for mode in ('file','pipe'):
            source = film if decode else raw
            subject = source if mode=='file' else 'pipe:0'
            command = lambda exe:whole_decode(exe,subject,'yuv411p') if decode else whole_encode(exe,subject,dither)
            jobs.append(measured(operation+'-'+mode,'program',actors,command,first,work,36,counts['children_per_arm'][mode],source if mode=='pipe' else None))
    return jobs


def wnv1_jobs(study,products,work):
    actors,film,stream,packets = inputs(study,products)
    source = studies()[study.manifest.get('foundation',study.id)]
    oracle = pixels(source)
    width,height = stream['width'],stream['height']
    images = [oracle.pixels(p,width,height)[0] for p in packets]
    golden = work/'winnov.yuv'
    golden.write_bytes(b''.join(images))
    if (len(packets),golden.stat().st_size)!=(86,3302400):
        raise ValueError('WNV1 requires the original 86-frame dense YUV422P movie')
    (work/'wnv1-qualification.json').write_text(json.dumps(dict(frames=len(images),source_packets=len(packets),
             compressed_packet_bytes=sum(map(len,packets)),width=width,height=height,active_movie_bytes=golden.stat().st_size),indent=2)+'\n')
    counts = study.manifest['children_per_arm']
    jobs = []
    if 'foundation' not in study.manifest:
        loops = study.manifest['movie_loops']
        history = dict(packets=86,frames=86,invalid=0,bytes=golden.stat().st_size,repeat=loops)
        resident = lambda exe:[exe.with_name('resident'),film,golden,loops,'clock']
        jobs.append(measured('movie-resident','avi-resident',actors,resident,golden,work,86*loops,counts['resident'],history=history,
                             qualification_command=lambda exe:[exe.with_name('resident'),film,golden,loops,'proof']))
    for mode in ('file','pipe'):
        command = lambda exe:whole_decode(exe,film if mode=='file' else 'pipe:0','yuv422p')
        jobs.append(measured('movie-'+mode,'program',actors,command,golden,work,86,counts[mode],film if mode=='pipe' else None))
    return jobs
