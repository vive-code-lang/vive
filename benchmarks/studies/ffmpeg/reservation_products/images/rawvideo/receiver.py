"""Three original film frames, independent tagged packet bytes and registered encode clocks."""
from functools import partial
import json

from model import Job
from registered import exact
from reservation_products import studies


def packets(raw, tag, width, height):
    if tag == 'auto':
        return raw
    out = bytearray(raw)
    if tag == 'yuv2':
        frame_bytes = len(raw)//3
        signed_chroma = bytes(i^128 for i in range(256))
        for start in range(0,len(raw),frame_bytes):
            chroma = slice(start+1,start+2*width*height,2)
            out[chroma] = raw[chroma].translate(signed_chroma)
    else:
        for destination,source in enumerate((6,7,0,1,2,3,4,5)):
            out[destination::8] = raw[source::8]
    return bytes(out)


def clocks(frame_bytes, loops, sample, path):
    r = json.loads(path.read_text())
    if (r['packets'],r['bytes'],r['sample']) != (loops,frame_bytes*loops,sample):
        raise ValueError(f'{path.name} has an unexpected encoded packet history')
    return dict(operation_ns=r['cpu_ns'],registered_cpu_ns=r['cpu_ns'],registered_wall_ns=r['wall_ns'],
                packets=r['packets'],packet_bytes=r['bytes'],sampled_packet_bytes_sum=r['sample'])


def jobs(study, products, work):
    foundation = studies()['rawvideo-encoder']
    frames = products.inputs.get('frames',foundation.output(products.cache)/'frames')
    actors = {arm:study.exe(products,arm) for arm in study.manifest['arms']}
    counts = json.loads(products.inputs['counts'].read_text()) if 'counts' in products.inputs else {}
    jobs = []
    for c in foundation.manifest['cases']:
        file = frames/(c['name']+'.raw')
        expected = packets(file.read_bytes(),c['tag'],c['width'],c['height'])
        frame_bytes = c['width']*c['height']*{'rgb24':3,'yuyv422':2,'rgba64be':8}[c['format']]
        if len(expected) != 3*frame_bytes:
            raise ValueError(f'{file} must supply three complete frames')
        loops = counts.get(c['name'],c['bounded_packets'])
        sample = sum(expected[(i%3)*frame_bytes+i%frame_bytes] for i in range(loops))
        args = [c['width'],c['height'],c['format'],c['tag'],file]
        output = {arm:work/(c['name']+'-'+arm+'.packets') for arm in actors}
        commands = {arm:[exe,*args,loops,'-',32] for arm,exe in actors.items()}
        proof = {arm:[exe,*args,3,output[arm],32] for arm,exe in actors.items()}
        jobs.append(Job(c['name'],commands,partial(exact,expected),loops,'encoded frame',
                        inner_timer=partial(clocks,frame_bytes,loops,sample),qualification=proof,output_files=output))
    return jobs
