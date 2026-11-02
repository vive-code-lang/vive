"""Exercise the registered JPEG-LS pipe probe on marker boundaries and original media."""
import argparse
import json
import struct
import subprocess
from pathlib import Path

from check import client, run


def segment(marker, payload=b''):
    return b'\xff' + bytes([marker]) + (len(payload) + 2).to_bytes(2, 'big') + payload


def scores(stock, checked, originals):
    soi, sof = b'\xff\xd8', b'\xff\xf7'
    cases = []
    def add(label, wire, expected):
        cases.append((label, wire, expected))

    for marker in range(256):
        payload = b'\x00\x01' if marker == 0xdd else b'comment\xff\xf7data'
        expected = 51 if marker == 0xf7 or marker in (0xdd,0xf8,0xfe) or 0xe0 <= marker <= 0xef else 0
        add(f'marker-{marker:02x}', soi + segment(marker, payload) + sof, expected)
    for f in originals:
        wire = f.read_bytes()
        pos = wire.index(sof) + 2
        for n in range(pos + 1):
            add(f'{f.name}-prefix-{n}', wire[:n], 51 if n == pos else 0)
        add(f'{f.name}-full', wire, 51)
    for n in (1, 2, 3, 7, 127, 1023):
        add(f'fill-{n}', soi + b'\xff' * n + sof, 51)
    for n in (0, 1, 2, 3, 4, 5, 0xff, 0xffff):
        add(f'empty-app-{n}', soi + b'\xff\xe0' + n.to_bytes(2, 'big') + sof, 51 if n == 2 else 0)
        add(f'dri-{n}', soi + b'\xff\xdd' + n.to_bytes(2, 'big') + b'\x00\x01' + sof, 51 if n == 4 else 0)
    for n in range(2,10):
        add(f'physical-dri-{n}',soi+segment(0xdd,bytes(n-2))+sof,51 if 4<=n<=6 else 0)
        add(f'physical-lse-{n}',soi+segment(0xf8,bytes(n-2))+sof,51 if n>=3 else 0)
    for name, head in [('SOF0',b'\xff\xc0'),('SOS',b'\xff\xda'),('EOI',b'\xff\xd9'),('SOI',soi),
                       ('stuffed',b'\xff\x00'),('RST0',b'\xff\xd0'),('ordinary',b'x'),('non-SOI',b'\xff\x01')]:
        add(name,soi + head + sof,0)
    add('embedded-SOF-in-APP',soi + segment(0xee,b'\x00'+sof+b'\x00'),0)
    add('several-segments',soi + segment(0xe2,sof) + segment(0xfe) + segment(0xdd,b'\x00\x01') + sof,51)
    add('maximum-segment',soi + segment(0xef,b'\xff\xf7' + b'\0' * 65531) + sof,51)
    rows=b''.join(struct.pack('<I',len(wire))+wire for _,wire,_ in cases)
    stock_rows=run([stock],rows).stdout.decode().splitlines()
    selected=run([checked],rows).stdout.decode().splitlines()
    protected=run([checked,'guard'],rows).stdout.decode().splitlines()
    report=[]
    for (label,wire,wanted),native,ours,guard in zip(cases,stock_rows,selected,protected,strict=True):
        old,jpeg0,winner0,best0=native.split()
        new,jpeg1,winner1,best1=ours.split()
        assert int(old)==(51 if wire.startswith(soi+sof) else 0),(label,native)
        assert int(new)==wanted and int(guard)==wanted and jpeg0==jpeg1,(label,wanted,native,ours,guard)
        if wanted:
            assert winner1=='jpegls_pipe' and int(best1)==51,(label,ours)
        elif old==new:
            assert (winner0,best0)==(winner1,best1),(label,native,ours)
        report.append({'case':label,'bytes':len(wire),'original':native,'selected':ours,'guarded_score':int(guard)})
    return report


def media(apps, originals, work):
    rows=[]
    for f in originals:
        source=f.read_bytes()
        forms={f.name:source, 'APP2-'+f.name:source[:2]+segment(0xe2,b'\xff\xf7metadata')+source[2:],
               'COM-'+f.name:source[:2]+segment(0xfe,b'probe')+source[2:]}
        if f.name=='ilv0_rst.jls':
            preset = b'\1' + struct.pack('>5H',255,3,7,21,64)
            forms['LSE-'+f.name]=source[:2]+segment(0xf8,preset)+source[2:]
        for name,wire in forms.items():
            path=work/name;path.write_bytes(wire)
            decoded=None;packets=None
            for arm,root in apps.items():
                for mode in ('file','auto_stdin','explicit_stdin'):
                    fmt=['-f','image2pipe','-c:v','jpegls'] if mode=='explicit_stdin'else []
                    filename=path if mode=='file'else 'pipe:0'
                    stdin=wire if mode!='file'else None
                    options=[*fmt,'-i',filename]
                    proc=run([root/'ffmpeg','-v','error','-threads','1',*options,'-map','0:v:0','-threads:v','1',
                              '-pix_fmt','rgb24','-c:v','rawvideo','-f','rawvideo','pipe:1'],stdin,checked=False)
                    expected=183 if arm=='stock' and mode=='auto_stdin' and not wire.startswith(b'\xff\xd8\xff\xf7')else 0
                    assert proc.returncode==expected,(name,arm,mode,proc.returncode,proc.stderr)
                    probe_fmt=['-f','jpegls_pipe'] if mode=='explicit_stdin' else []
                    probe=run([root/'ffprobe','-v','quiet',*probe_fmt,'-show_streams','-show_packets','-show_data','-of','json',filename],stdin,checked=False)
                    if expected:
                        assert proc.stdout==b'' and probe.returncode!=0
                    else:
                        assert proc.stdout and (decoded is None or decoded==proc.stdout),(name,arm,mode)
                        decoded=proc.stdout
                        parsed=json.loads(probe.stdout);assert probe.returncode==0 and parsed['streams'][0]['codec_name']=='jpegls'
                        data=[(p['size'],p['data'])for p in parsed['packets']]
                        assert data and (packets is None or data==packets),(name,arm,mode)
                        packets=data
                    rows.append({'input':name,'arm':arm,'transport':mode,'status':proc.returncode,'rgb24_bytes':len(proc.stdout),'ffprobe_status':probe.returncode})
    return rows


def competitors(apps, clients, originals):
    rows=[]
    for codec, winner in (('mjpeg','jpeg_pipe'),('png','png_pipe'),('bmp','bmp_pipe'),('ppm','ppm_pipe')):
        ref=run([apps['stock']/'ffmpeg','-v','error','-threads','1','-i',originals[0],'-frames:v','1','-vf','scale=19:13','-threads:v','1','-c:v',codec,'-f','image2pipe','pipe:1']).stdout
        images=[('original',ref)]
        if codec=='mjpeg':
            images.append(('embedded-SOF55-APP14',ref[:2]+segment(0xee,b'Adobe\0\xff\xf7')+ref[2:]))
            images.append(('embedded-SOF55-COM',ref[:2]+segment(0xfe,b'\xff\xf7')+ref[2:]))
        for variant,wire in images:
            request=struct.pack('<I',len(wire))+wire
            out=[run([clients[arm]],request).stdout.decode().strip()for arm in ('stock','vive')]
            assert out[0]==out[1]and out[1].split()[0]=='0' and out[1].split()[2]==winner,(codec,variant,out)
            rows.append({'codec':codec,'variant':variant,'bytes':len(wire),'original_and_selected':out[0]})
    return rows


def reference(apps, samples, decoder, work):
    rows=[]
    for name in ('ilv0_rst.jls','ilv1_rst.jls'):
        original=(samples/name).read_bytes()
        assert original[2:8]==b'\xff\xdd\0\4\0\1'
        baseline=run([decoder,samples/name]).stdout
        variants={'DRI16':original,'LSE':original[:2]+segment(0xf8,b'\1'+struct.pack('>5H',255,3,7,21,64))+original[2:],
                  'DRI24':original[:2]+segment(0xdd,b'\0\0\1')+original[8:],
                  'DRI32':original[:2]+segment(0xdd,b'\0\0\0\1')+original[8:]}
        for mode,wire in variants.items():
            path=work/(mode+'-'+name);path.write_bytes(wire)
            assert run([decoder,path]).stdout==baseline
            native=run([apps['stock']/'ffmpeg','-v','error','-threads','1','-i',path,
                        '-pix_fmt','rgb24','-threads:v','1','-f','rawvideo','pipe:1'],checked=False)
            checked=run([apps['vive']/'ffmpeg','-v','error','-threads','1','-i','pipe:0',
                         '-pix_fmt','rgb24','-threads:v','1','-f','rawvideo','pipe:1'],wire,checked=False)
            expected=(69,b'')if mode in ('DRI24','DRI32')else (0,baseline)
            assert (native.returncode,native.stdout)==(checked.returncode,checked.stdout)==expected
            probe=run([apps['vive']/'ffprobe','-v','quiet','-show_format','-show_packets','-of','json','pipe:0'],wire)
            obj=json.loads(probe.stdout)
            assert obj['format']['format_name']=='jpegls_pipe' and [int(x['size'])for x in obj['packets']]==[len(wire)]
            rows.append({'input':name,'segment':mode,'charls_rgb_bytes':len(baseline),'native_file_and_selected_pipe_status':checked.returncode,
                         'ffmpeg_rgb_bytes':len(checked.stdout),'selected_probe':'jpegls_pipe','matched_public_packet_bytes':len(wire)})
    return rows


def main(a):
    originals=sorted(a.samples.glob('*.jls'));assert len(originals)==6
    a.work.mkdir(parents=True,exist_ok=True)
    apps={arm:a.build/arm for arm in ('stock','vive')}
    cls={}
    for arm,build in apps.items():
        cls[arm]=a.work/(arm+'-scores')
        client(build,'jpegls_scores.c',cls[arm],a.build/'link/libvive_imagepipe.a' if arm=='vive'else None,a.cc)
    report={'registered_scores':scores(cls['stock'],cls['vive'],originals),'real_media':media(apps,originals,a.work/'media'),'competing_formats':competitors(apps,cls,originals)}
    if a.charls:
        report['charls_preset_and_restart']=reference(apps,a.samples,a.charls,a.work/'media')
    a.report.write_text(json.dumps(report,indent=2)+'\n')
    print(len(report['registered_scores']),'public probes;',len(report['real_media']),'physical FFmpeg/FFprobe rows')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('build','work','samples','report'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--cc',default='clang');parser.add_argument('--charls',type=Path)
    args=parser.parse_args();(args.work/'media').mkdir(parents=True,exist_ok=True);main(args)
