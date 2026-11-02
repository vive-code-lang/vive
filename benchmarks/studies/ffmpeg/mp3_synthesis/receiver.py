"""The fixed DCT experiment's complete registered and standalone MP3 decoders."""
from functools import partial
import json
from pathlib import Path

from archived import module
from model import Job

HERE = Path(__file__).resolve().parent
INPUTS = ('mp3-conformance/compl.bit','mp3-conformance/he_44khz.bit',
          'minimp3/l3-test45.bit','minimp3/l3-he_mode.bit')
ARMS = {'stock':'before/stock/ffmpeg', 'standalone-before':'before/standalone/vive-ffmpeg',
        'standalone-after':'after/standalone/vive-ffmpeg', 'registered-before':'before/vive/ffmpeg',
        'registered-after':'after/vive/ffmpeg'}


def synthesis(products,work):
    from recipes import sized
    original = module(products,'mp3-synthesis','mpaudio/float/benchmark.py')
    programs = {arm:products.exe(arm,'historical/mp3-synthesis/'+path) for arm,path in ARMS.items()}
    rows = json.loads((HERE/'history.json').read_text())['median_ms']
    sizes = {(r['input'],r['format']):r['raw_pcm_bytes_per_round']//8 for r in rows}
    jobs = []
    for path in INPUTS:
        name = Path(path).name
        sample = products.inputs.get(name,products.cache/'mpaudio-registered/samples'/path)
        for fmt in ('s16le','f32le'):
            job = name+'-'+fmt
            if products.requested_jobs and job not in products.requested_jobs:
                continue
            qualification = {arm:original.command(exe,sample,1,'pipe:1','mp3',fmt,True)
                             for arm,exe in programs.items()}
            commands = {arm:original.command(exe,sample,1,'/dev/null','mp3',fmt,True)
                        for arm,exe in programs.items()}
            jobs.append(Job(job,commands,partial(sized,sizes[name,fmt]),1,'complete file decode',
                            qualification=qualification))
    return jobs, ('One fresh complete fixed-point decoder process per input, format and arm. '
                  'Compare all S16LE or F32LE output bytes against stock and the original byte count '
                  'before timing the /dev/null command. The historical clock summed eight such processes.')


def window(products,work):
    from recipes import sized
    original = module(products,'mp3-window','mpaudio/float/benchmark.py')
    programs = {arm:products.exe(arm,'historical/mp3-window/'+path) for arm,path in
                [('stock','before/stock/ffmpeg'),('original','before/vive/ffmpeg'),('grouped','after/vive/ffmpeg')]}
    cells = json.loads((HERE/'window-history.json').read_text())['cases']
    by_name = {Path(path).name:path for path in INPUTS}
    jobs=[]
    for cell in cells:
        name=cell['input']
        if products.requested_jobs and name not in products.requested_jobs:
            continue
        sample=products.inputs.get(name,products.cache/'mpaudio-registered/samples'/by_name[name])
        qualify={arm:original.command(exe,sample,8,'pipe:1') for arm,exe in programs.items()}
        commands={arm:original.command(exe,sample,8,'/dev/null') for arm,exe in programs.items()}
        jobs.append(Job(name,commands,partial(sized,cell['bytes']),8,'complete input traversal',
                        qualification=qualify))
    return jobs, ('The original single-process x86 mp3float decoder command loops each complete stream eight '
                  'times. All raw F32LE bytes must match stock and the original byte count. Compare the '
                  'original window and its four-output grouped implementation using the same fixed and '
                  'IEEE compilers and FFmpeg configuration.')
