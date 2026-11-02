"""Prepare the original Lena-derived streams and run the registered P5/P6 configurations."""
from array import array
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

from model import Job

HERE = Path(__file__).resolve().parent


def original_driver(path):
    spec = importlib.util.spec_from_file_location('netpbm_original_timing',path)
    timing = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(timing)
    return timing


def prepare(study,products,work):
    timing_file = study.source(products.sources,'client')/'ports/ffmpeg/pnm/decoder/timing.py'
    timing = original_driver(timing_file)
    dataset = (study.source(products.sources,'experiment') if 'experiment' in study.manifest['sources'] else study.directory)/study.manifest['original_dataset']
    setup = json.loads((dataset/'setup.json').read_text())
    actors = {arm:study.exe(products,arm).parent for arm in study.manifest['arms']}
    lena = products.inputs.get('lena')
    if lena is None:
        lena = products.inputs['media']/'fate-lena.ppm'
    if lena.stat().st_size!=setup['input_bytes']:
        raise ValueError('the retained FATE Lena PPM contains 196,668 bytes')
    original = json.loads((dataset/'pixels.json').read_text())['rows']
    expected = {(r['arm'],r['case']):r for r in original}
    wanted = {r['case'] for r in original}
    if products.requested_jobs:
        wanted = {key for key in setup['keys'] if any(
            key+'-'+mode in products.requested_jobs for mode in ('resident','cli'))}
    observed = {r['case'] for r in original if r['arm']=='observe'}
    controls = {arm:study.output(products.cache)/arm for arm in study.manifest.get('pixel_controls',{})}
    cases = {}
    pixels = []
    for width,height in ((64,48),(960,540)):
        for kind,codec,pixel,maximum in timing.FORMATS:
            key = f'{width}x{height}-p{kind}-{pixel}'
            if key not in wanted:
                continue
            command = [actors['stock']/'ffmpeg','-nostdin','-v','error','-filter_threads','1','-threads','1','-i',lena,
                       '-vf',f'scale={width}:{height}','-frames:v','1','-threads','1','-c:v','rawvideo','-pix_fmt',pixel,
                       '-f','rawvideo','pipe:1']
            raw = subprocess.check_output(command)
            pitch = len(raw)//height
            if kind==1:
                rows = [b''.join(format(b,'08b').encode() for b in raw[y:y+pitch])[:width] for y in range(0,len(raw),pitch)]
                body = b'\n'.join(rows)+b'\n'
            elif kind<4:
                body = b'\n'.join(' '.join(map(str,raw[i:i+16])).encode() for i in range(0,len(raw),16))+b'\n'
            else:
                body = raw
            wire = timing.make_header(kind,width,height,maximum)+body
            output_pixel = pixel
            if maximum>255 and sys.byteorder=='little':
                words = array('H')
                words.frombytes(raw)
                words.byteswap()
                raw = words.tobytes()
                output_pixel = pixel.removesuffix('be')+'le'
            frames = max(2,min(256,(4<<20)//max(len(raw),len(wire))))
            case = dict(key=key,kind=kind,codec=codec,pixel=output_pixel,width=width,height=height,
                        packet_bytes=len(wire),raw_bytes=len(raw),cli_frames=frames)
            packet,raster,stream = work/(key+'.pnm'),work/(key+'.raw'),work/(key+'-stream.pnm')
            packet.write_bytes(wire)
            raster.write_bytes(raw)
            stream.write_bytes(wire*frames)
            for arm,actor in (actors|controls).items():
                if arm=='observe' and key not in observed:
                    continue
                child = subprocess.run(list(map(str,timing.cli(actor,case,stream))),capture_output=True,check=True)
                decoded = child.stdout
                if decoded!=raw*frames:
                    raise ValueError(arm+' changed the complete '+key+' stream')
                check = subprocess.check_output([actor/'resident',codec,output_pixel,packet,raster,'0'],stderr=subprocess.DEVNULL)
                _,_,stride,wire_bytes,pixel_bytes = map(int,check.split())
                if (wire_bytes,pixel_bytes)!=(len(wire),len(raw)):
                    raise ValueError(arm+' observed a different '+key+' packet or frame extent')
                row = {'arm':arm,'case':key,'frames':frames,'bytes':len(decoded),'stride':stride}
                if 'nb_read_packets' in expected[arm,key]:
                    probe = [actor/'ffprobe','-v','error','-threads','1','-f',codec+'_pipe','-count_packets',
                             '-show_entries','stream=codec_name,nb_read_packets','-of','json',stream]
                    record = json.loads(subprocess.check_output(probe))['streams'][0]
                    row.update(codec_name=record['codec_name'],nb_read_packets=int(record['nb_read_packets']))
                if arm=='observe':
                    calls,byte_count = next(line.split()[1:] for line in child.stderr.splitlines() if line.startswith(b'netpbm_swap '))
                    row.update(calls=int(calls),swap_input_bytes=int(byte_count))
                pixels.append(row)
            cases[key] = case
    for source in setup['cases']:
        if source['key'] not in wanted:
            continue
        case = cases[source['key']]
        if any(case[k]!=source[k] for k in ('kind','codec','pixel','width','height','packet_bytes','raw_bytes','cli_frames')):
            raise ValueError('the prepared original geometry differs for '+source['key'])
    rows = {(r['arm'],r['case']):r for r in pixels}
    for previous in original:
        if previous['case'] not in wanted:
            continue
        current = rows[previous['arm'],previous['case']]
        if any(current[k]!=v for k,v in previous.items()):
            raise ValueError('a historical full-stream pixel or endian-map observer changed')
    (work/'pixels.json').write_text(json.dumps(pixels,separators=(',',':'))+'\n')
    (work/'cases.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
    return timing_file,dataset,setup,actors,cases


def result_key(path):
    result = json.loads(path.read_text())
    return result['frames'],result['verified_pixel_bytes'],result['packet_bytes'],result['output_pixel']


def jobs(study,products,work):
    timing,dataset,setup,actors,cases = prepare(study,products,work)
    result = []
    for key in setup['keys']:
        if key not in cases:
            continue
        for mode in ('resident','cli'):
            count = min(64,setup['repetitions'][key+'/'+mode]) if mode=='resident' else 1
            frames = count*(cases[key]['cli_frames'] if mode=='cli' else 1)
            commands = {arm:[sys.executable,HERE/'observe.py',timing,actor,work,key,mode,count] for arm,actor in actors.items()}
            result.append(Job(key+'-'+mode,commands,result_key,frames,'decoded frame',
                              inner_timer=lambda p:json.loads(p.read_text()),operation_units=frames))
    return result
