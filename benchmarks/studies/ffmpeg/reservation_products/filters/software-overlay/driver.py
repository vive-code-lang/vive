"""Time software overlay's real slice worker, full registered pull, and FFmpeg command."""
from pathlib import Path
from statistics import median
import subprocess

from model import Job
from reservation_products.filters import common
from reservation_products.filters.build import retrieve
from reservation_products.filters.registered import build

# The original planes, stamp dimensions, coordinates, and alpha modes.
SHAPES = (
    ('420-logo','yuv420p','yuva420p','yuv420',1920,1080,352,198,32,22,0,2),
    ('420-full','yuv420p','yuva420p','yuv420',1920,1080,1920,1080,0,0,0,2),
    ('422-full','yuv422p','yuva422p','yuv422',1280,720,1280,720,0,0,0,2),
    ('444-full','yuv444p','yuva444p','yuv444',1280,720,1280,720,0,0,0,2),
    ('nv12','nv12','yuva420p','yuv420',1920,1080,960,540,180,70,0,2),
    ('p10','yuv420p10le','yuva420p10le','yuv420p10',1920,1080,960,540,180,70,0,2),
    ('yuva','yuva420p','yuva420p','yuv420',1280,720,640,360,120,60,2,2),
    ('rgba','rgba','bgra','rgb',1920,1080,960,540,180,70,2,2),
    ('rgb24','rgb24','rgba','rgb',1280,720,1280,720,0,0,0,2),
    ('premul','rgba','bgra','rgb',1280,720,640,360,120,70,2,1),
)
FILMS = (('720p422','yuv422p','yuva422p','yuv422',1280,720,640,360),
         ('1080p420','yuv420p','yuva420p','yuv420',1920,1080,960,540),
         ('1080p10','yuv420p10le','yuva420p10le','yuv420p10',1920,1080,960,540),
         ('1080pRGBA','rgba','rgba','rgb',1920,1080,960,540),
         ('1080pNV12','nv12','yuva420p','yuv420',1920,1080,960,540))
ROLES = ('stock','native','selected')


def clocks(path):
    rows = [list(map(int,line.split()[1:])) for line in path.read_text().splitlines() if line.startswith('group ')][1:]
    return {'operation_ns':median(r[2] for r in rows),'registered_graph_group_ns':[r[1] for r in rows],
            'registered_slice_group_ns':[r[2] for r in rows],'observed_pixel_sums':[r[3] for r in rows]}


def film_inputs(study,products,origin,work):
    def media(key,path):
        return products.inputs.get(key) or retrieve('https://fate-suite.ffmpeg.org/'+path,products.cache/'filter-sdk'/path)
    film = media('overlay-cavs','cavs/cavs.mpg')
    if 'overlay-'+origin+'-stamp' in products.inputs:
        return film, products.inputs['overlay-'+origin+'-stamp']
    png = media('overlay-stamp','filter/pixelart0.png')
    ff = [study.exe(products,origin+'-stock-cli'),'-nostdin','-v','error','-threads','1','-filter_threads','1']
    still = subprocess.check_output([*ff,'-i',png,'-vf','scale=27:19:flags=bilinear,format=rgba','-an','-frames:v','1',
                                     '-threads:v','1','-c:v','rawvideo','-f','rawvideo','pipe:1'])
    assert len(still)==27*19*4
    frames = bytearray()
    for index in range(3):
        frame = bytearray(still)
        for y in range(19):
            for x in range(27):
                at = 4*(27*y+x)+3
                frame[at] = frame[at]*((x*23+y*11+index*41)&255)//255
        frames.extend(frame)
    stamp = work/(origin+'-stamp.mkv')
    subprocess.run([*ff,'-f','rawvideo','-pixel_format','rgba','-video_size','27x19','-framerate','25','-i','pipe:0',
                    '-threads:v','1','-c:v','ffv1','-pix_fmt','bgra','-level','3','-f','matroska','-y',stamp],input=frames,check=True)
    return film, stamp


def jobs(study,products,work):
    result = []
    for origin in common.ORIGINS:
        for name,main,sub,kind,w,h,ow,oh,x,y,ma,sa in SHAPES:
            for suffix,loops,groups in [('pilot',2,4),('release',5,8)]:
                key = f'{origin}-{name}-{suffix}'
                if not common.requested(products,key):
                    continue
                head = [main,sub,f'format={kind}:x={x}:y={y}',w,h,ow,oh,'normal',1,ma,sa]
                wires = {role:work/f'{key}-{role}.planes' for role in ROLES}
                calls = {role:[study.exe(products,origin+'-'+role),*head,loops,groups,1,0,1,'-'] for role in ROLES}
                proofs = {role:[study.exe(products,origin+'-'+role),*head,1,1,1,0,1,wires[role]] for role in ROLES}
                result.append(Job(key,calls,Path.read_bytes,loops*groups*ow*oh,'blended overlay pixels',inner_timer=clocks,
                                  qualification=proofs,output_files=wires,operation_units=loops*ow*oh))
        assets = None
        for name,main,sub,kind,w,h,ow,oh in FILMS:
            key = f'{origin}-{name}-cli'
            if not common.requested(products,key):
                continue
            if assets is None:
                assets = film_inputs(study,products,origin,work)
            film,stamp = assets
            graph = f'[0:v]scale={w}:{h}:flags=bilinear,format={main}[m];[1:v]scale={ow}:{oh}:flags=bilinear,format={sub}[s];[m][s]overlay=format={kind}:x=48:y=34[out]'
            options = ['-nostdin','-hide_banner','-v','error','-filter_complex_threads','1','-threads','1','-i',film,
                       '-stream_loop','-1','-threads','1','-i',stamp,'-filter_complex',graph,'-map','[out]','-frames:v','12','-an','-threads:v','1']
            calls = {role:[study.exe(products,origin+'-'+role+'-cli'),*options,'-f','null','-'] for role in ROLES}
            proofs = {role:[study.exe(products,origin+'-'+role+'-cli'),*options,'-c:v','rawvideo','-flags','bitexact','-f','framecrc','pipe:1'] for role in ROLES}
            result.append(Job(key,calls,Path.read_bytes,12,'filtered video frames',qualification=proofs))
    return result
