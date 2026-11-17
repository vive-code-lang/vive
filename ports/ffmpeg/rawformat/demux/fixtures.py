"""Generate decodable elementary audio/video streams with a pristine FFmpeg executable."""
import argparse
import json
from pathlib import Path
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
AUDIO = {'ac3':('ac3',48000), 'eac3':('eac3',48000), 'sbc':('sbc',48000),
         'g722':('g722',16000), 'flac':('flac',32000),'mlp':('mlp',48000),'truehd':('truehd',48000)}
VIDEO = {'mjpeg':('mjpeg','mjpeg'),'h261':('h261','h261'),'h263':('h263','h263'),
         'mpeg1':('mpeg1video','mpeg1video'),'mpeg2':('mpeg2video','mpeg2video')}


def encode(bin, args):
    subprocess.run([bin,'-v','error','-y',*args],check=True,capture_output=True)


def generate(work, bin, audio, h264):
    work.mkdir(exist_ok=True,parents=True)
    for fmt,(codec,rate) in AUDIO.items():
        encode(bin,['-i',audio,'-map','0:a:0','-t','0.384','-ar',str(rate),'-ac','1' if fmt=='g722' else '2','-threads','1',
                    '-strict','experimental','-c:a',codec,'-f',fmt,work/fmt])
    width,height = 176,144
    video = work/'motion.yuv'
    with video.open('wb') as f:
        for frame in range(6):
            f.write(bytes(16+(x*3+y+frame*11)%220 for y in range(height) for x in range(width)))
            for direction in (1,-1):
                f.write(bytes(16+(x+direction*y+frame*5)%225 for y in range(height//2) for x in range(width//2)))
    for name,(codec,fmt) in VIDEO.items():
        encode(bin,['-f','rawvideo','-pix_fmt','yuv420p','-video_size',f'{width}x{height}','-framerate','25','-i',video,
                    '-c:v',codec,'-threads','1','-f',fmt,work/name])
    shutil.copyfile(h264,work/'h264')
    # The Ingenient packet header is 48 bytes followed by its complete JPEG.
    images = (work/'mjpeg').read_bytes()
    with (work/'ingenient').open('wb') as target:
        start = 0
        while start < len(images):
            end = images.index(b'\xff\xd9',start)+2
            assert images[start:start+2] == b'\xff\xd8'
            target.write(struct.pack('<4sIHH',b'MJPG',end-start,width,height)+bytes(36)+images[start:end])
            start = end
    (work/'data').write_bytes((work/'sbc').read_bytes())
    provenance = {'producer':subprocess.check_output([bin,'-version'],text=True).splitlines()[0],
                  'audio':audio.name,'audio_seconds':0.384,'video_frames':6,'video_size':[width,height],
                  'stock_h264_fixture':h264.name,'source_bytes':{p.name:p.stat().st_size for p in work.iterdir()
                      if p.name in (*AUDIO,*VIDEO,'h264','ingenient','data')}}
    (work/'provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--ffmpeg',type=Path,required=True)
    p.add_argument('--audio',type=Path,required=True)
    p.add_argument('--h264',type=Path,required=True)
    a=p.parse_args()
    generate(a.out,a.ffmpeg,a.audio,a.h264)
