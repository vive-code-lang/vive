"""Independent Alias PIX row packets, registered callback Ir and complete image commands."""
from functools import partial
from pathlib import Path
import json
import struct
import sys

from model import Job
from registered import exact
from reservation_products import studies
from reservation_products.images.download import fetch

HERE = Path(__file__).resolve().parent


def encode(raw, width, height, step):
    packet = bytearray(struct.pack('>5H',width,height,0,0,step*8))
    for y in range(height):
        x = 0
        while x<width:
            at = (y*width+x)*step
            pixel = raw[at:at+step]
            n = 1
            while n<255 and x+n<width and raw[at+n*step:at+(n+1)*step]==pixel:
                n += 1
            packet.append(n)
            packet.extend(pixel)
            x += n
    return bytes(packet)


def decode(packet):
    width,height,_,_,depth = struct.unpack('>5H',packet[:10])
    step = depth//8
    raw,at = bytearray(),10
    for _ in range(height):
        x = 0
        while x<width:
            count,pixel = packet[at],packet[at+1:at+1+step]
            if not count or x+count>width or len(pixel)!=step:
                raise ValueError('invalid Alias PIX run')
            raw.extend(pixel*count)
            at += 1+step
            x += count
    if at!=len(packet):
        raise ValueError('Alias PIX input has trailing data')
    return width,height,step,bytes(raw)


def fixtures(products,work):
    result = {}
    media = products.inputs.get('media',products.cache/'historical/samples/aliaspix')
    for name in ('first','firstgray'):
        source = media/(name+'.pix')
        if not source.is_file():
            fetch(source,'https://fate-suite.ffmpeg.org/aliaspix/'+name+'.pix')
        packet = source.read_bytes()
        width,height,step,raw = decode(packet)
        if encode(raw,width,height,step)!=packet:
            raise ValueError(f'{source} does not use the original row packing')
        result[name] = width,height,step,raw,packet
    for step in (1,3):
        for width in (1,254,255,256,257,513):
            raw = bytearray()
            for y in range(3):
                for x in range(width):
                    tag = 19+y*13 if y==0 else (x*17+y*3)%251 if y==1 else x//255+117
                    raw.extend((tag+77*j)%256 for j in range(step))
            result[f'run-{step}-{width}'] = width,3,step,bytes(raw),encode(raw,width,3,step)
        for run in (2,8,32,127,254,255):
            raw = b''.join(bytes((29+17*y+block*21+65*j)%256 for j in range(step))*run
                           for y in range(3) for block in range(4))
            result[f'uniform-{step}-{run}'] = 4*run,3,step,raw,encode(raw,4*run,3,step)
    files = {}
    for name,(w,h,step,raw,packet) in result.items():
        input_file,packet_file = work/(name+'.input'),work/(name+'.pix')
        input_file.write_bytes(raw)
        packet_file.write_bytes(packet)
        files[name] = w,h,step,input_file,packet_file
    return files


def callback(name,kind,files,actors,work):
    width,height,step,raw,packet = files
    source,target = (packet,raw) if kind=='dec' else (raw,packet)
    symbol = 'decode_frame' if kind=='dec' else 'encode_frame'
    outputs,proof,commands = {},{},{}
    for arm,exe in actors.items():
        output = work/(name+'-'+arm+'.media')
        args = [exe.with_name('held'),kind,source,output,'normal',1]
        if kind=='enc':
            args += [width,height,step]
        outputs[arm],proof[arm] = output,args
        commands[arm] = [sys.executable,HERE/'guest.py',symbol,target,*args]
    return Job(name,commands,partial(exact,target.read_bytes()),1,'registered callback',
               inner_timer=lambda p:json.loads(p.read_text()),qualification=proof,output_files=outputs)


def whole(name,kind,transport,files,actors):
    _,_,step,raw,packet = files
    is_file = transport=='file'
    args = ['-v','error','-nostdin','-threads','1','-f','alias_pix' if is_file else 'image2pipe']
    if not is_file:
        args += ['-frame_size',packet.stat().st_size]
    args += ['-c:v','alias_pix','-i',packet if is_file else 'pipe:0','-map','0:v:0','-threads','1','-frames:v','1']
    if kind=='decode':
        args += ['-c:v','rawvideo','-pix_fmt','bgr24' if step==3 else 'gray','-f','rawvideo','-']
    else:
        args += ['-c:v','alias_pix','-f','image2pipe','-']
    expected = (raw if kind=='decode' else packet).read_bytes()
    return Job(name,{a:[exe,*args]for a,exe in actors.items()},partial(exact,expected),1,'complete FFmpeg command',
               stdin_files=None if is_file else {a:packet for a in actors})


def jobs(study, products, work):
    files = fixtures(products,work)
    actors = {arm:study.exe(products,arm) for arm in study.manifest['arms']}
    if study.id=='alias-pix':
        original = [('dec','first'),('dec','firstgray'),('enc','first'),('enc','firstgray'),('dec','run-3-513'),('enc','run-1-513')]
        result = [callback(kind+'-'+n,kind,files[n],actors,work) for kind,n in original]
        result.extend(whole(n+'-'+kind+'-'+transport,kind,transport,files[n],actors) for n in ('first','firstgray')
                      for kind in ('decode','encode') for transport in ('file','stdin'))
        return result
    curve = {arm:exe for arm,exe in actors.items() if not arm.endswith('-local')}
    controls = {arm:exe for arm,exe in actors.items() if arm.endswith(('-checked','-generic','-local'))}
    result = [callback(kind+'-'+n,kind,files[n],curve,work) for n in files for kind in ('dec','enc')
              if kind=='dec' or not n.startswith('uniform-')]
    result.extend(callback('local-dec-'+n,'dec',files[n],controls,work) for n in ('first','firstgray','run-1-513','run-3-513'))
    return result
