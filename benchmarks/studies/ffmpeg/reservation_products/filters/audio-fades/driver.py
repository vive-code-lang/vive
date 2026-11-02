"""Run the original 30-second fade and crossfade commands on repeated stereo FATE music."""
from pathlib import Path
import wave

from model import Job
from reservation_products.filters import common
from reservation_products.filters.build import retrieve
from reservation_products.filters.registered import build

SHAPES = (
    ('linear-fade','afade=t=in:d=30:curve=tri',False,30),
    ('sine-fade','afade=t=out:d=30:curve=qsin',False,30),
    ('overlap','acrossfade=d=20:c1=log:c2=exp',True,40),
    ('separate','acrossfade=d=20:o=0:c1=qsin:c2=hsin',True,60),
)


def music(products,work,name):
    filename = name+'_2ch_44kHz_s16.wav'
    original = products.inputs.get(name+'-wav') or retrieve('https://fate-suite.ffmpeg.org/audio-reference/'+filename,
                                                            products.cache/'filter-sdk'/filename)
    result = work/(name+'-30s.wav')
    with wave.open(str(original),'rb') as wav:
        params, data = wav.getparams(),wav.readframes(wav.getnframes())
    assert (params.framerate,params.nchannels,params.sampwidth)==(44100,2,2)
    size = 30*44100*4
    with wave.open(str(result),'wb') as wav:
        wav.setparams(params)
        wav.writeframes((data*(size//len(data)+1))[:size])
    return result


def jobs(study,products,work):
    files = {}
    result = []
    for origin in common.ORIGINS:
        for label,graph,cross,seconds in SHAPES:
            for cohort,roles in [('release',('stock','native','transfer','curve')),('block',('native','block32','curve','block128','block256'))]:
                if cohort=='block' and origin!='official':
                    continue
                key = f'{origin}-{label}-{cohort}'
                if not common.requested(products,key):
                    continue
                options = ['-nostdin','-nostats','-v','error','-threads','1','-filter_threads','1','-filter_complex_threads','1']
                for name in ('luckynight','chorusnoise') if cross else ('luckynight',):
                    if name not in files:
                        files[name] = music(products,work,name)
                    options += ['-i',files[name]]
                options += ['-filter_complex' if cross else '-af',graph,'-c:a','pcm_s16le']
                calls = {role:[study.exe(products,origin+'-'+role),*options,'-f','null','-'] for role in roles}
                proof = {role:[study.exe(products,origin+'-'+role),*options,'-f','s16le','pipe:1'] for role in roles}
                result.append(Job(key,calls,Path.read_bytes,seconds*44100,'stereo output sample frames',qualification=proof))
    return result
