"""Read the original resident clocks or sum the native FFmpeg children's CPU and wall clocks."""
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from reservation_products.images.netpbm_endian.measurement import original_driver


def observe(timing,actor,work,case,mode,count):
    os.setpriority(os.PRIO_PROCESS,0,19)
    key = case['key']
    raw = (work/(key+'.raw')).read_bytes()
    if mode=='resident':
        command = [actor/'resident',case['codec'],case['pixel'],work/(key+'.pnm'),work/(key+'.raw'),count]
        child,body = timing.host.child(list(map(str,command)))
        cpu,wall,stride,wire,pixels = map(int,body.split())
        if (wire,pixels)!=(case['packet_bytes'],len(raw)):
            raise ValueError('the native AVCodec host changed the graded extents')
        children = [child]
        frames = count
        verified = 2*len(raw)
    else:
        command = timing.cli(actor,case,work/(key+'-stream.pnm'))
        reference = raw*case['cli_frames']
        children = []
        for _ in range(count):
            child,body = timing.host.child(list(map(str,command)))
            if body!=reference:
                raise ValueError('the complete native FFmpeg command changed a frame')
            children.append(child)
        cpu = sum(child['cpu'] for child in children)
        wall = sum(child['wall'] for child in children)
        stride = None
        frames = count*case['cli_frames']
        verified = count*len(reference)
    samples = [{k:v for k,v in child.items() if isinstance(v,(int,float)) or k=='affinity'} for child in children]
    return dict(operation_ns=cpu,operation_wall_ns=wall,frames=frames,children=len(children),child_samples=samples,
                verified_pixel_bytes=verified,packet_bytes=case['packet_bytes'],dense_frame_bytes=len(raw),
                output_pixel=case['pixel'],row_stride=stride)


def main():
    path,actor,work,key,mode,count = sys.argv[1:]
    work = Path(work)
    case = json.loads((work/'cases.json').read_text())[key]
    print(json.dumps(observe(original_driver(Path(path)),Path(actor),work,case,mode,int(count)),separators=(',',':')))


if __name__=='__main__':
    main()
