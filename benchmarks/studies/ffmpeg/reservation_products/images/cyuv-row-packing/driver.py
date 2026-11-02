"""Run the two actual films through both original CYUV/Aura row placements."""
from functools import partial
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

from model import Job
from registered import exact
from reservation_products.images.download import fetch
from reservation_products.images.registered_avi.build import build
from reservation_products.images.registered_avi.receiver import measured

HERE = Path(__file__).resolve().parent
GEOMETRY = {'cyuv':(176,144,150),'aura':(160,120,24)}


def cli(exe,source,first=False):
    prefix = ['-nostdin','-v','error','-threads','1'] if first else ['-nostdin','-threads','1','-v','error']
    return [exe,*prefix,'-f','avi','-i',source,'-map','0:v:0','-an',*(['-frames:v','1'] if first else []),
            '-fps_mode','passthrough','-threads','1','-c:v','rawvideo','-pix_fmt','yuv411p','-f','rawvideo','pipe:1']


def guest(name,marker,actors,film,frame,work):
    commands,outputs = {},{}
    for arm,exe in actors.items():
        target = work/(name+'-'+arm+'.yuv411p')
        outputs[arm] = target
        commands[arm] = [sys.executable,HERE/'guest.py',marker,arm,frame,target,work/(name+'-'+arm+'.callgrind'),
                         *cli(exe.with_name('profile-ffmpeg'),film,True)]
    return Job(name,commands,partial(exact,frame.read_bytes()),1,'complete registered first frame',
               output_files=outputs,inner_timer=lambda path:json.loads(path.read_text()),qualification=commands)


def jobs(study,products,work):
    module = study.source(products.sources,'scalar')/'ports/ffmpeg/cyuv/qualify.py'
    spec = importlib.util.spec_from_file_location('cyuv_original_pixels',module)
    oracle = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oracle)
    actors = {arm:study.exe(products,arm) for arm in study.manifest['arms']}
    probe = next(iter(actors.values())).with_name('ffprobe')
    result = []
    for codec,relative in oracle.FILMS.items():
        width,height,frames = GEOMETRY[codec]
        root = products.inputs.get('media',products.cache/'historical/samples')
        film = products.inputs.get(codec) or fetch(root/relative,'https://fate-suite.ffmpeg.org/'+relative)
        info = subprocess.check_output([probe,'-v','error','-f','avi','-i',film,'-select_streams','v:0','-show_packets',
                    '-show_streams','-show_data','-show_entries','stream=codec_name,width,height,pix_fmt:packet=pos,size,data','-of','json'])
        stream,packets = oracle.parse_packets(info)
        valid,bad = oracle.picture_packets(codec,width,height,packets)
        if (stream['codec_name'],stream['width'],stream['height'],stream['pix_fmt'],len(valid))!=(codec,width,height,'yuv411p',frames):
            raise ValueError(f'{relative} changed its original film geometry')
        decoded = [oracle.pixels(codec,width,height,packet) for packet in valid]
        gold = work/(codec+'.yuv411p')
        gold.write_bytes(b''.join(decoded))
        first = work/(codec+'-first.yuv411p')
        first.write_bytes(decoded[0])
        history = dict(packets=len(packets),frames=frames,invalid=len(bad),bytes=gold.stat().st_size,repeat=8)
        resident = lambda exe:[exe.with_name('resident'),film,gold,8,'clock']
        proof = lambda exe:[exe.with_name('resident'),film,gold,8,'proof']
        result.append(measured(codec+'-resident','avi-resident',actors,resident,gold,work,8*frames,1,
                               history=history,packet_units=8*len(packets),qualification_command=proof))
        for transport in ('file','pipe'):
            source = film if transport=='file' else 'pipe:0'
            result.append(measured(codec+'-'+transport,'program',actors,lambda exe:cli(exe,source),gold,work,frames,2,
                                   film if transport=='pipe' else None))
        fourth = json.loads(info)['packets'][3]
        prefix = work/(codec+'-first-four-packets.avi')
        prefix.write_bytes(film.read_bytes()[:int(fourth['pos'])+int(fourth['size'])])
        external = {arm:exe for arm,exe in actors.items() if arm.startswith('release-')}
        for label,subject in (('first',film),('four-packet',prefix)):
            result.append(guest(codec+'-'+label+'-send','avcodec_send_packet',actors,subject,first,work))
            result.append(guest(codec+'-'+label+'-external-row','vive_cyuv_row',external,subject,first,work))
    return result
