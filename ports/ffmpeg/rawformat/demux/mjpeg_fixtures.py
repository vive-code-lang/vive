"""Independent media and marker sequences for registered MJPEG probe scoring."""
import random
import subprocess


def run(cmd, data=None):
    return subprocess.run(cmd, input=data, capture_output=True, check=True).stdout


SOI, EOI = b'\xff\xd8', b'\xff\xd9'
SOF, SOS = b'\xff\xc0\x00\x02', b'\xff\xda\x00\x02'
HEADER = b'\r\nContent-Type: image/jpeg\r\n'
UNIT = SOI + SOF + SOS + EOI


def pictures(work, generator, fate):
    width, height = 96, 64
    rgb = bytes((x * (3 + c) + y * (5 - c) + t * 29) & 255
                for t in range(6) for y in range(height) for x in range(width) for c in range(3))
    motion = run([generator,'-v','error','-f','rawvideo','-pix_fmt','rgb24','-s',f'{width}x{height}',
                  '-i','pipe:0','-threads','1','-c:v','mjpeg','-f','mjpeg','pipe:1'],rgb)
    frames = [v + EOI for v in motion.split(EOI)[:-1]]
    assert len(frames)==6 and b''.join(frames)==motion and all(f.startswith(SOI) for f in frames)
    multipart = run([generator,'-v','error','-f','mjpeg','-i','pipe:0','-c','copy','-f','mpjpeg','pipe:1'],motion)
    assert multipart.startswith(b'--') and b'\r\nContent-type: image/jpeg\r\n' in multipart
    canonical=multipart.replace(b'\r\nContent-type:',b'\r\nContent-Type:')
    nosize = b''.join(b'--vive'+HEADER+b'\r\n'+f+b'\r\n' for f in frames)+b'--vive--\r\n'
    data = {'single':frames[0],'two':b''.join(frames[:2]),'three':b''.join(frames[:3]),'motion':motion,
            'multipart':multipart,'multipart-canonical':canonical,'multipart-no-length':nosize,
            'prefixed-multipart':b'preview\r\n'+canonical,
            'raw-content-type':HEADER+motion}
    for key in ('george-insect-rgb-baseline','george-insect-rgb-progressive','jpg-8930-1'):
        data[key]=(fate/'jpg'/(key+'.jpg')).read_bytes()
    data['fate-baseline-sequence']=data['george-insect-rgb-baseline']*3
    for key,blob in data.items():
        (work/(key+'.bin')).write_bytes(blob)
    return data


def corpus(media):
    fixed={**media, 'empty':b'', 'frame':UNIT, 'two-frames':UNIT*2, 'three-frames':UNIT*3,
           'five-one-invalid':b'\xff\x05'+UNIT*5, 'six-one-invalid':b'\xff\x05'+UNIT*6,
           'lossless-f7':UNIT.replace(b'\xff\xc0',b'\xff\xf7'),
           'repeat-scan':SOI+SOF+SOS+SOS+EOI, 'no-soi-prefix':b'x'+UNIT,
           'segment-marker':SOI+b'\xff\xe2\x00\x04\xff\xc0'+SOF+SOS+EOI,
           'tagged-open-scan':SOI+b'\xff\xe0\x00\x07JFIF\x00'+SOF+SOS,
           'truncated-app':SOI+b'\xff\xe1\x00\x07Exif'[:-2], 'stuffed':UNIT.replace(SOS,SOS+b'\xff\x00'),
           'multipart-match-0':HEADER+UNIT*3, 'multipart-match-99':b' ' * 99+HEADER+UNIT*3,
           'multipart-match-100':b' '*100+HEADER+UNIT*3,
           'multipart-ending-1':UNIT*3+HEADER+b'x', 'multipart-ending-2':UNIT*3+HEADER+b'xx',
           'multipart-case':HEADER.replace(b'Content-Type',b'content-type')+UNIT*3}
    cases=[(name,b,0,0) for name,b in fixed.items()]
    for name,data in media.items():
        for ext in range(3):
            for mime in range(3):
                if ext or mime:
                    cases.append((f'{name}/extension-{ext}/mime-{mime}',data,ext,mime))
        for n in set(range(min(40,len(data)+1))) | {len(data)-2,len(data)-1,len(data)//2}:
            cases.append((f'{name}/prefix-{n}',data[:n],0,0))
    for marker in range(256):
        m=b'\xff'+bytes([marker])+b'\x00\x02'
        for i,buf in enumerate((m+UNIT,SOI+m+SOF+SOS+EOI,SOI+SOF+m+SOS+EOI,SOI+SOF+SOS+m+EOI,UNIT+m+UNIT*5)):
            cases.append((f'marker-{marker}-{i}',buf,0,0))
    rng=random.Random(240811)
    for i in range(2000):
        parts=[SOI,SOF,SOS,EOI,b'\xff\xc4',b'\xff\xf7\0\2',HEADER,UNIT,b'\xff\xc8',b'\xff\0',b'\xff\xff']
        data=b''.join(rng.choice(parts) if rng.randrange(4) else rng.randbytes(rng.randrange(12))
                      for _ in range(rng.randrange(24)))
        cases.append((f'seeded-{i}',data,rng.randrange(3),rng.randrange(3)))
    return fixed,cases
