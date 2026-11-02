"""Generate the original 20 valid CYUV/Aura packets and their independently decoded active planes."""
from pathlib import Path
import importlib.util
import random


def fixtures(port,folder):
    spec = importlib.util.spec_from_file_location('stride_cyuv_pixels',port/'pixels.py')
    pixel = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pixel)
    folder.mkdir(parents=True,exist_ok=True)
    for codec in ('cyuv','aura'):
        for fmt in ('raw','planar'):
            for width,height in ((8,2),(8,8),(8,128),(4,512),(4,4096)):
                size = 2*width*height if fmt=='raw' else 48+height*(width//4)*3
                data = random.Random(0x6311+size+len(codec)).randbytes(size)
                key = f'{codec}-{fmt}-{width}x{height}'
                packet,golden = folder/(key+'.pkt'),folder/(key+'.pixels')
                packet.write_bytes(data)
                golden.write_bytes(pixel.pixels(codec,width,height,data))
                yield key,codec,fmt,width,height,packet,golden
