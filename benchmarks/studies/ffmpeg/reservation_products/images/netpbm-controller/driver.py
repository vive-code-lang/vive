"""Registered decoder, parser and twelve-command Netpbm controller workloads."""
from functools import partial
from pathlib import Path
import json
import struct
import sys

from model import Job
from registered import exact


def build(study, args):
    from .build import build_products
    build_products(study, args)


def fixtures(work, media):
    width, height = 257, 192
    paths = {name:work/file for name,file in [('small','small.pgm'),('pam','packed.pam'),('pfm','full.pfm'),
                                                ('phm','half.phm'),('ascii','comments.pgm'),('binary','compact.pnm')]}
    small = b'P5\n# generated Netpbm\n9 5\n255\n'+bytes((i*37+(i//3)*91)%256 for i in range(45))
    paths['small'].write_bytes(small)
    paths['binary'].write_bytes(small*128)
    paths['ascii'].write_bytes((b'P2\n8 5\n15\n'+b'1 2 3 4 5 6 7 8\n'*5+b'# A long comment skips P symbols.\n')*256)
    paths['pam'].write_bytes(f'P7\nWIDTH {width}\nHEIGHT {height}\nDEPTH 4\nMAXVAL 255\nTUPLTYPE RGB_ALPHA\nENDHDR\n'.encode()
                             +bytes(range(256))*(width*height*4//256))
    for key, magic, fmt in [('pfm','F','f'),('phm','H','e')]:
        block = struct.pack('<'+fmt*384,*[(x%31-14)*0.25 for x in range(384)])
        count = width*height*3
        paths[key].write_bytes(f'P{magic}\n{width} {height}\n-1.0\n'.encode()
                               +(block*((count+383)//384))[:count*struct.calcsize(fmt)])
    paths['lena'],paths['yuv'] = media/'fate-lena.ppm',media/'vsynth-yuv.pgmyuv'
    return paths


def report(expected, loops, path):
    elapsed, frames, size, foot = map(int,path.read_text().split())
    observed = [frames,size,foot]
    if observed != [n*loops for n in expected] or elapsed <= 0:
        raise ValueError(f'{path.name} has unexpected frame count, bytes, footprint or clock')
    return dict(operation_ns=elapsed, frames=frames, active_or_parser_bytes=size, footprint=foot)


def observation(expected, path):
    fields = report(expected,1,path)
    del fields['operation_ns']
    return fields


def jobs(study, products, work):
    actors = {arm:study.exe(products,arm) for arm in study.manifest['arms']}
    media = products.inputs.get('media',study.output(products.cache)/'fixtures')
    paths = fixtures(work,media)
    counts = json.loads(products.inputs['counts'].read_text()) if 'counts' in products.inputs else {}
    rows = []
    for name, scope in study.manifest['cases'].items():
        expected = scope['per_pass']
        if name in ('file','stdin'):
            film = paths['lena']
            golden = film.read_bytes()[-256*256*3:]
            source = film if name=='file' else 'pipe:0'
            args = ['-nostdin','-v','error','-threads','1','-f','ppm_pipe','-i',source,'-frames:v','1','-f','rawvideo','pipe:1']
            proof = {arm:[exe,*args] for arm,exe in actors.items()}
            commands = {arm:[sys.executable,study.directory/'whole.py',exe,film,name] for arm,exe in actors.items()}
            stdin = {arm:film for arm in actors} if name=='stdin' else None
            rows.append(Job(name,commands,partial(exact,golden),12,'complete FFmpeg command',
                            inner_timer=partial(report,expected,12),qualification=proof,stdin_files=stdin))
            continue
        loops = counts.get(name,scope['bounded_passes'])
        args = [scope['chunk'],scope['codec'],paths[name]]
        commands = {arm:[exe.with_name('bench'),loops,*args] for arm,exe in actors.items()}
        proof = {arm:[exe.with_name('bench'),1,*args] for arm,exe in actors.items()}
        unit = 'parser pass' if scope['chunk'] >= 0 else 'registered frame'
        rows.append(Job(name,commands,partial(observation,expected),loops,unit,
                        inner_timer=partial(report,expected,loops),qualification=proof))
    return rows
