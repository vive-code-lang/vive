"""Grade complete packet sequences and decoded pixels, then time the original FFmpeg commands."""
from functools import partial
from pathlib import Path
import json
import subprocess
import sys

from model import Job
from registered import exact
from reservation_products.images.download import fetch

HERE = Path(__file__).resolve().parent


def movie_observation(expected, counts, path):
    exact(expected,path)
    return counts


def jobs(study,products,work):
    m = study.manifest
    actors = {arm:study.exe(products,arm) for arm in m['arms']}
    stock = next(exe for arm,exe in actors.items() if arm.endswith('-stock'))
    probe = products.inputs.get('probe',stock.with_name('ffprobe'))
    media = products.inputs.get('media',products.cache/'historical/samples')
    film = products.inputs.get('film',media/m['sample'])
    if not film.is_file():
        fetch(film,'https://fate-suite.ffmpeg.org/'+m['sample'])
    prefixes = [case for case in m.get('prefixes', ())
                if {case['name'], case['name']+'-guest'} & products.requested_jobs]
    result = []
    for case in (*m['cases'], *prefixes):
        key = case['name']
        source = film
        if case['transport']=='stdin':
            source = products.inputs.get('faststart',work/'faststart.mov')
            if not source.is_file():
                subprocess.run([stock,'-nostdin','-v','error','-y','-i',film,'-map','0:v:0','-c','copy',
                                '-movflags','+faststart',source],check=True)
        frames = ['-frames:v', str(case['frame_limit'])] if 'frame_limit' in case else []
        args = ['-nostdin','-y','-v','error','-threads','1','-filter_threads','1','-bitexact','-i',
                'pipe:0' if case['transport']=='stdin' else source,'-map','0:v:0',*frames,'-an','-c:v',m['codec'],
                '-threads','1','-pix_fmt',m['format'],*case.get('options',[]),'-bitexact']
        golden = work/(key+'-stock-golden.mov')
        with source.open('rb') as stream:
            subprocess.run([stock,*args,golden],stdin=stream if case['transport']=='stdin' else None,check=True)
        packets = json.loads(subprocess.check_output([probe,'-v','error','-show_packets','-select_streams','v:0',
                     '-show_entries','packet=size,flags','-of','json',golden]))['packets']
        decoded = subprocess.check_output([stock,'-nostdin','-v','error','-threads','1','-filter_threads','1','-i',golden,
                     '-map','0:v:0','-c:v','rawvideo','-threads','1','-pix_fmt',m['decoded_format'],'-f','rawvideo','pipe:1'])
        counts = dict(mov_bytes=golden.stat().st_size,frames=len(packets),packet_bytes=sum(int(p['size']) for p in packets),
                      keyframes=sum('K' in p['flags'] for p in packets),decoded_bytes=len(decoded))
        if m['codec']=='smc':
            original = subprocess.check_output([stock,'-nostdin','-v','error','-threads','1','-filter_threads','1',
                       '-i',film,'-map','0:v:0',*frames,'-c:v','rawvideo','-threads','1','-pix_fmt','rgb24','-f','rawvideo','pipe:1'])
            if original!=decoded:
                raise ValueError('the SMC round trip changed an original film pixel')
        for field,value in case['expected'].items():
            if counts[field]!=value:
                raise ValueError(f'{key} reports {counts[field]} {field}, expected {value}')
        (work/(key+'.movie-qualification.json')).write_text(json.dumps(counts,indent=2)+'\n')
        outputs = {arm:work/(key+'-'+arm+'.mov') for arm in actors}
        commands = {arm:[exe,*args,outputs[arm]] for arm,exe in actors.items()}
        observe = partial(movie_observation,golden.read_bytes(),counts)
        result.append(Job(key,commands,observe,len(packets),'encoded frame',output_files=outputs,
                          stdin_files={a:source for a in actors} if case['transport']=='stdin' else None))
        if case.get('guest'):
            guest = {arm:[sys.executable,HERE/'guest.py',m['guest_symbol'],golden,outputs[arm],
                          exe.with_name('profile-ffmpeg'),*args,outputs[arm]] for arm,exe in actors.items()}
            result.append(Job(key+'-guest',guest,observe,len(packets),'encoded frame',qualification=commands,
                              output_files=outputs,inner_timer=lambda p:json.loads(p.read_text())))
    return result
