"""Cross-decode standalone checked Layer III into S16LE with the pinned FFmpeg fixed decoder."""
import argparse
import ctypes.util
import json
import os
from pathlib import Path
import selectors
import subprocess as sp
import sys
import tempfile

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];sys.path.insert(0,str(HERE))
from fixed_build import build
from client_check import extra_samples
from scalefactors_check import intensity_fixture
from stereo_registered_check import joint_fixture


def run(binary,path,pipe,stock=False,render=False):
    source='pipe:0' if pipe else str(path)
    cmd=([binary,'-v','error','-c:a','mp3','-f','mp3','-i',source,'-map','0:a:0','-c:a','pcm_s16le','-f','s16le','pipe:1']
         if stock else [binary,*(['--raw'] if render else []),'-' if pipe else path])
    with tempfile.TemporaryFile() as pcm,tempfile.TemporaryFile() as log:
        proc=sp.run(cmd,input=path.read_bytes() if pipe else None,stdout=pcm,stderr=log,timeout=25)
        pcm.seek(0);log.seek(0);return proc.returncode,pcm.read(),log.read().decode()


def compare(binary,ffmpeg,probe,path,stock_api=None):
    result=[]
    for pipe in (False,True):
        rc,pcm,log=run(binary,path,pipe);s,ref,err=run(ffmpeg,path,pipe,True)
        raw_rc,rendered,raw_log=run(binary,path,pipe,render=True)
        assert rc==raw_rc==s==0 and rendered==ref,(path,pipe,rc,s,len(rendered),len(ref),log[-120:],err[-120:])
        if stock_api:
            with tempfile.NamedTemporaryFile() as tmp:
                sp.run([stock_api,'mp3','s16p','pipe:0' if pipe else path,tmp.name],input=path.read_bytes() if pipe else None,
                       stdout=sp.DEVNULL,stderr=sp.PIPE,check=True,timeout=25)
                tmp.seek(0);assert pcm==tmp.read(),(path,pipe,'native frame PCM')
        q=sp.run([probe,'-v','error','-f','mp3','-i','pipe:0' if pipe else path,'-show_frames',
                  '-show_streams','-show_entries','stream=sample_rate:frame=pkt_pos,pts,nb_samples,channels','-of','json'],
                 input=path.read_bytes() if pipe else None,capture_output=True,check=True,timeout=25)
        oracle=json.loads(q.stdout);rate=int(oracle['streams'][0]['sample_rate'])
        frames=[tuple(map(int,l.split())) for l in log.splitlines()]
        expected=[(int(f['pkt_pos']),int(f['pts']),f['nb_samples'],f['channels'],rate) for f in oracle['frames']]
        assert frames==expected,(path,pipe,frames[:2],expected[:2],frames[-2:],expected[-2:])
        layouts=sorted(set(f[3] for f in frames))
        if len(layouts)==1: assert pcm==ref
        result.append({'origin':'pipe' if pipe else 'file','frames':len(frames),'samples':sum(f[2] for f in frames),
                       'native_pcm_bytes':len(pcm),'raw_pcm_bytes':len(rendered),'rate':rate,'native_layouts':layouts})
    return {'input':path.name,'transports':result}


def boundaries(binary,source,out):
    data=source.read_bytes();rc,ref,log=run(binary,source,False);assert rc==0
    trace=[tuple(map(int,l.split())) for l in log.splitlines()];end=trace[1][0];start=trace[0][0]
    first_bytes=trace[0][2]*trace[0][3]*2;side=end+4+(0 if data[end+1]&1 else 2)
    corrupt=bytearray(data);corrupt[side+4]=255;corrupt[side+5]|=128
    cases=[('invalid-big-values',bytes(corrupt)),('partial-next-side',data[:end+8]),('partial-header',data[:end+1])]
    for name,src in cases:
        f=out/(name+'.mp3');f.write_bytes(src)
        for pipe in (False,True):
            rc,got,report=run(binary,f,pipe)
            assert rc==1 and got==ref[:first_bytes] and 'refused at physical end' in report,(name,pipe,rc,len(got))
    p=sp.Popen([binary,'-'],stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
    try:
        with selectors.DefaultSelector() as ready:
            ready.register(p.stdout,selectors.EVENT_READ)
            p.stdin.write(data[:end-1]);assert not ready.select(.12)
            p.stdin.write(data[end-1:end]);assert ready.select(5)
            got=bytearray()
            while len(got)<first_bytes: got.extend(os.read(p.stdout.fileno(),first_bytes-len(got)))
            assert got==ref[:first_bytes] and p.poll() is None
            p.stdin.write(data[end:end+8]);assert not ready.select(.12)
            p.stdin.close();assert p.wait(5)==1 and p.stdout.read()==b''
    finally:
        if p.poll() is None:p.kill();p.wait()
    return {'strict_refusal_file_pipe':6,'held_writer_first_packet_offset':start,'held_writer_pcm_bytes':first_bytes}


def switching_rate(binary, probe, stock_api, samples, out):
    # Two physically independent encoder streams change from 44,100 to
    # 48,000 Hz. The public PCM API reports each native frame's actual rate.
    data=bytearray()
    for name in ('mpeg1-joint-crc.mp3','mpeg1-stereo-vbr.mp3'):
        path=samples/name;raw=path.read_bytes()
        packets=json.loads(sp.check_output([probe,'-v','error','-f','mp3','-i',path,'-show_packets',
             '-show_entries','packet=pos,size','-of','json']))['packets']
        for pkt in packets[:14]:
            at=int(pkt['pos']);data+=raw[at:at+int(pkt['size'])]
    path=out/'switching-rate.mp3';path.write_bytes(data);origins=[]
    for pipe in (False,True):
        rc,pcm,trace=run(binary,path,pipe);assert rc==0
        expected=json.loads(sp.run([probe,'-v','error','-f','mp3','-i','pipe:0' if pipe else path,
            '-show_packets','-show_frames','-show_entries','packet=duration:frame=pkt_pos,pts,nb_samples,channels','-of','json'],
            input=data if pipe else None,check=True,capture_output=True).stdout)['packets_and_frames']
        frames=[x for x in expected if x['type']=='frame'];packets=[x['duration'] for x in expected if x['type']=='packet']
        rows=[tuple(map(int,line.split())) for line in trace.splitlines()]
        assert [row[:4] for row in rows]==[(int(f['pkt_pos']),int(f['pts']),f['nb_samples'],f['channels']) for f in frames]
        assert [row[4] for row in rows]==[44100]*14+[48000]*14
        assert packets==[368640]*17+[338688]*11
        if stock_api:
            with tempfile.NamedTemporaryFile() as tmp:
                sp.run([stock_api,'mp3','s16p','pipe:0' if pipe else path,tmp.name],input=data if pipe else None,
                       stdout=sp.DEVNULL,stderr=sp.PIPE,check=True)
                tmp.seek(0);assert pcm==tmp.read()
        rc,partial,_=run(binary,path,pipe,render=True)
        assert rc==1 and partial==pcm[:14*1152*4]
        origins.append({'origin':'pipe' if pipe else 'file','native_frames':28,'native_pcm_bytes':len(pcm),
                        'new_parser_duration_from_packet':18,'raw_prefix_bytes_before_rate_refusal':len(partial)})
    return origins


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--ffmpeg',type=Path,required=True);p.add_argument('--ffprobe',type=Path,required=True);p.add_argument('--samples',type=Path,required=True)
    p.add_argument('--lame',default=ctypes.util.find_library('mp3lame'),help='Optional LAME 3.100 library for all nine rates in mono/stereo')
    p.add_argument('--stock-api',type=Path,help='Optional original registered-api client for every variable-layout native frame')
    p.add_argument('--conformance-vectors',type=Path,help='Optional pinned minimp3 vectors directory')
    p.add_argument('--cc',default=os.environ.get('CC','cc'));p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);binary=build(a.native.resolve(),out,a.cc,a.sanitize)
    samples=a.samples.resolve();inputs=sorted([*samples.glob('*.mp3'),*samples.glob('mp3-conformance/*.bit'),*samples.glob('mpegaudio/*.mp3')]);assert inputs
    if a.lame:inputs+=extra_samples(out,a.lame)
    authored=[]
    for name,data in [('lsf-intensity',intensity_fixture()),('joint-mpeg1',joint_fixture(False)),('joint-lsf',joint_fixture(True))]:
        f=out/(name+'.mp3');f.write_bytes(data);authored.append(f)
    report={'sanitized':a.sanitize,'all_rate_channels':bool(a.lame),
            'real_inputs':[compare(binary,a.ffmpeg.resolve(),a.ffprobe.resolve(),f,a.stock_api) for f in inputs],
            'authored':[compare(binary,a.ffmpeg.resolve(),a.ffprobe.resolve(),f,a.stock_api) for f in authored],
            'boundaries':boundaries(binary,samples/'mpeg1-joint-crc.mp3',out)}
    report['rate_transition']=switching_rate(binary,a.ffprobe.resolve(),a.stock_api,samples,out)
    if a.conformance_vectors:
        names=('l3-he_mode','l3-test45','l3-test46','M2L3_bitrate_16_all','M2L3_bitrate_22_all',
               'M2L3_bitrate_24_all','M2L3_compl24','M2L3_noise')
        report['independent_vectors']=[compare(binary,a.ffmpeg.resolve(),a.ffprobe.resolve(),a.conformance_vectors/(name+'.bit'),a.stock_api)
                                       for name in names]
        invalid=a.conformance_vectors/'l3-nonstandard-big-iscf.bit'
        for pipe in (False,True):
            rc,d,_=run(binary,invalid,pipe,render=True);sr,s,_=run(a.ffmpeg.resolve(),invalid,pipe,stock=True)
            assert rc!=0 and sr!=0 and d==s==b''
        report['rejected_independent_vector']={'input':invalid.name,'file_and_pipe':'both original and standalone refused without PCM'}
    (out/'fixed-results.json').write_text(json.dumps(report,indent=2)+'\n');print('matched',len(inputs),'real inputs and',len(authored),'authored fixtures on file and pipe')

if __name__=='__main__':main()
