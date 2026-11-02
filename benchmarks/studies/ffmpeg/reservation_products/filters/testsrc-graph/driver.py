"""The moving RGB24 test chart, timed as a held graph and as two original FFmpeg requests."""
import json
from pathlib import Path

from model import Job
from reservation_products.filters.common import ORIGINS, requested
from reservation_products.filters.marked_jobs import marked
from reservation_products.filters.registered import build


def clock(path):
    data = json.loads(path.read_text())
    return {'operation_ns':data['wall_ns'],'registered_graph_cpu_ns':data['cpu_ns'],
            'pixel_sum':data['pixel_sum'],'first_last_pts':data['first_last_pts']}


def jobs(study,products,work):
    result = []
    roles = ('stock','selected')
    for origin in ORIGINS:
        for width,height,frames in ((320,240,128),(1920,1080,24)):
            size = f'{width}x{height}'
            for kind,count in [('bounded',8),('original',frames)]:
                name = f'{origin}-resident-{size}-{kind}'
                if requested(products,name):
                    out = {r:work/(name+'-'+r+'.rgb24') for r in roles}
                    proof = {r:[study.exe(products,origin+'-'+r),width,height,count,out[r]] for r in roles}
                    cmd = {r:[study.exe(products,origin+'-'+r),width,height,count,'--time'] for r in roles}
                    result.append(Job(name,cmd,Path.read_bytes,count,'post-warmup registered frame pulls',
                                      qualification=proof,output_files=out,inner_timer=clock))
            args = ['-nostdin','-v','error','-noauto_conversion_filters','-filter_complex_threads','1','-lavfi',
                    f'testsrc=size={size}:rate=5:duration=0.4:sar=7/5:decimals=2,format=rgb24',
                    '-threads:v','1','-c:v','rawvideo','-f','rawvideo','pipe:1']
            for region,scope in [('whole','whole'),('registered',{'stock':'function=test_fill_picture',
                                                                 'selected':'function=moving_testsrc_fill'})]:
                name = f'{origin}-ir-{size}-{region}'
                if requested(products,name):
                    cmd = {r:[study.exe(products,origin+'-'+r+'-cli'),*args] for r in roles}
                    result.append(marked(name,cmd,cmd,Path.read_bytes,2,'generated RGB24 frames',scope))
    return result
