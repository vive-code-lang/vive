"""Registered PCM decode/re-encode commands, with independent public AVCodec byte oracles."""
from functools import partial
import json
from pathlib import Path
import re
import sys

from archived import module
from model import HERE, Job

HISTORY = HERE/'pcm_codecs/history.json'
SMALL, STREAM = 64*1024, 16*1024*1024

# All names run at 64 KiB. These original streaming cells cover the reported
# conversion gaps. Any other original 16 MiB cell can be selected with --job.
STREAM_CODECS = {
    'linear': {'pcm_u8', 'pcm_s16be_planar'},
    'xor': {'pcm_u16be', 'pcm_s24le', 'pcm_u24be', 'pcm_s32be', 'pcm_f32be'},
}
PRODUCTS = {
    'linear': {'stock': ('pcm-codecs-linear','stock'), 'before': ('pcm-codecs-linear','vive'),
               'lowering': ('pcm-codecs-lowering','vive'), 'checked': ('pcm-codecs-final','vive')},
    'xor': {'stock': ('pcm-codecs-xor','stock'), 'previous': ('pcm-codecs-previous','vive'),
            'checked': ('pcm-codecs-xor','vive')},
}


def api_observations(check, clients, codec, directory):
    """Exercise each codec direction separately so an inverse conversion cannot mask a bad result."""
    bits = int(re.search(r'\d+', codec).group())
    width = bits//8
    endian = 'big' if 'be' in codec else 'little'
    rows = []
    for direction in ('encode','decode'):
        encode = direction == 'encode'
        size = 4 if encode and width == 3 else width
        values = check.samples(size*8, 513*2, 211)
        data = b''.join(value.to_bytes(size, sys.byteorder if encode else endian) for value in values)
        expected = check.convert(data, codec[4], bits, endian, encode)
        stem = codec+'-'+direction
        (directory/(stem+'.input')).write_bytes(data)
        (directory/(stem+'.expected')).write_bytes(expected)
        observations = {}
        for name, client in clients.items():
            result = check.run([client, direction, codec, '2', str(len(data))], data)
            if result.stdout != expected:
                raise ValueError(f'{codec} {direction}: {name} differs from the independent byte conversion')
            (directory/(stem+'-'+name+'.bytes')).write_bytes(result.stdout)
            observations[name] = {'bytes':len(result.stdout), 'stderr':result.stderr.decode()}
        rows.append({'codec':codec,'direction':direction,'channels':2,'frames':513,'input_bytes':len(data),
                     'output_bytes':len(expected),'arms':observations})
    return rows


def roundtrips(products, work, family):
    from recipes import sized
    profile = 'pcm-codecs-'+family
    original = module(products, profile, 'pcm/codec/bench.py')
    check = module(products, profile, 'pcm/codec/check.py')
    programs = {name:products.exe(name, f'historical/{group}/{side}/ffmpeg')
                for name,(group,side) in PRODUCTS[family].items()}
    api_dir = work/'public-api'
    api_dir.mkdir()
    api_source = products.sources/profile/'ports/ffmpeg/pcm/api.c'
    clients = {}
    for name, exe in programs.items():
        # The lowering-only arm uses the original FFmpeg objects with a new checked library.
        sdk = programs['before'].parent if name == 'lowering' else exe.parent
        archive = exe.parent.parent/'link/libvive_pcm_codec.a' if name == 'lowering' else None
        clients[name] = check.client(sdk,api_dir/(name+'-api'),api_source,archive)
    cells = json.loads(HISTORY.read_text())[family]['cells']
    jobs, observations, sources = [], [], {}
    for codec in original.CODECS:
        selected = []
        for size in (SMALL, STREAM):
            name = codec+('-64k' if size == SMALL else '-16m')
            if (name in products.requested_jobs if products.requested_jobs else
                    size == SMALL or codec in STREAM_CODECS[family]):
                selected.append((size, name))
        if not selected:
            continue
        observations.extend(api_observations(check, clients, codec, api_dir))
        for size, name in selected:
            if size not in sources:
                sources[size] = original.source(work, size)
            coded = work/(name+'.nut')
            original.run(programs['stock'], *original.COMMON, '-f','s16le','-ar','44100','-ac','2',
                         '-i',sources[size],'-c:a',codec,'-flags:a','+bitexact','-f','nut',coded)
            cell = cells[name]
            if coded.stat().st_size != cell['encoded_input_bytes']:
                raise ValueError(f'{name}: the stock NUT fixture differs in size from the original')
            args = [*original.COMMON,'-i',coded,'-map','0:a','-c:a',codec,'-threads:a','1',
                    '-flags:a','+bitexact','-fflags','+bitexact','-f','nut']
            qualify = {arm:[exe,*args,'pipe:1'] for arm,exe in programs.items()}
            commands = {arm:[exe,*args,'/dev/null'] for arm,exe in programs.items()}
            jobs.append(Job(name,commands,partial(sized,cell['output_bytes']),size//4,
                            'stereo frame',qualification=qualify))
    (api_dir/'observations.json').write_text(json.dumps(observations,indent=2)+'\n')
    scope = ('Original single-threaded FFmpeg NUT decode and re-encode of the same registered PCM codec. '
             'Every complete output is compared to stock before timing the original /dev/null command. '
             'Separate public AVCodec encode and decode observations use the historical byte oracle. '
             'The 64 KiB inputs retain process startup; the 16 MiB inputs measure the longer command.')
    return jobs, scope


RECIPES = {'linear-pcm':partial(roundtrips,family='linear'), 'pcm-xor':partial(roundtrips,family='xor')}
