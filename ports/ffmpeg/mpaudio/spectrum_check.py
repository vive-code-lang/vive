"""Check a freestanding MP3 file/pipe spectrum against independently recorded stock coefficients."""
import argparse
import json
import os
from pathlib import Path
import selectors
import struct
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
EXPORTS={'packet':('mpa_prefix','mpa_footer'),'metadata':('mp3_stream_tag','mp3_present','mp3_clock','mp3_parser_clock'),
         'granule':('mp3_prepare','mp3_entropy_rows')}


def build(out,native,cc,sanitize):
    cs=[]
    for mod,names in EXPORTS.items():
        for name in names:
            target=out/(name+'.c');cs.append(target)
            with target.open('wb') as fp:sp.run([native,'export',HERE/(mod+'.vive'),name,'vive_'+name],stdout=fp,check=True)
    flags=['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if sanitize else ['-O2']
    binary=out/'spectrum';sp.run([cc,*flags,'-I',ROOT/'core/runtime',HERE/'spectrum.c',HERE/'stream.c',HERE/'spectrum_probe.c',*cs,'-o',binary],check=True)
    return binary


def observe(binary,path,pipe):
    with tempfile.TemporaryFile() as pcm,tempfile.TemporaryFile() as log:
        p=sp.run([binary,'-' if pipe else path],input=path.read_bytes() if pipe else None,stdout=pcm,stderr=log,timeout=25)
        pcm.seek(0);log.seek(0);lines=log.read().decode().splitlines()
        assert p.returncode in (0,1),lines[-3:]
        if p.returncode:
            assert lines[-1].startswith('refused at physical end '),lines[-5:]
            lines=lines[:-1]
        rows=[tuple(map(int,l.split())) for l in lines]
        data=pcm.read();assert len(data)==1152*sum(l[1] for l in rows)
        return p.returncode,rows,data


def compare(binary,path,gold):
    expected=[json.loads(l) for l in gold.read_text().splitlines()]
    results=[];outputs=[]
    for pipe in (False,True):
        rc,packets,data=observe(binary,path,pipe);assert rc==0,(path,pipe,packets[-1:]);outputs.append(data)
        i=0;concealed=0
        for pos,rows,hidden,channels,rate,pts,front,keep in packets:
            concealed+=hidden
            for r in range(rows):
                e=expected[i]
                assert (pos,r//channels,r%channels)==(e['offset'],e['gr'],e['ch']),(path,i)
                assert data[i*1152:(i+1)*1152]==struct.pack('<576h',*e['coeff']),(path,pos,r)
                i+=1
        assert i==len(expected) and concealed==sum(e['concealed'] for e in expected)
        results.append({'source':'pipe' if pipe else 'file','packets':len(packets),'granule_channels':i,
                        'concealed':concealed,'presented_samples':sum(x[-1] for x in packets)})
    assert outputs[0]==outputs[1]
    return {'input':path.name,'observations':results}


def negatives(binary,sample,out):
    data=sample.read_bytes();_,base,payload=observe(binary,sample,False)
    offset=base[1][0];cap=base[0][1]*1152
    # A bad second packet must not expose any portion of that packet or
    # erase the first published granule. Two final-CRC bytes span each case.
    bad=bytearray(data);side=offset+4+(0 if data[offset+1]&1 else 2)
    bad[side+4]=255;bad[side+5]|=128
    path=out/'bad.mp3';path.write_bytes(bad)
    for pipe in (False,True):
        rc,rows,got=observe(binary,path,pipe);assert rc==1 and len(rows)==1 and got==payload[:cap]
    # An open writer withholds a complete second frame and later truncates
    # its side. The first packet is readable as soon as its own bytes arrive.
    first_end=offset
    p=sp.Popen([binary,'-'],stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
    try:
        with selectors.DefaultSelector() as sel:
            sel.register(p.stdout,selectors.EVENT_READ)
            p.stdin.write(data[:first_end-1]);assert not sel.select(.12)
            p.stdin.write(data[first_end-1:first_end]);assert sel.select(5)
            got=bytearray()
            while len(got)<cap:got.extend(os.read(p.stdout.fileno(),cap-len(got)))
            assert got==payload[:cap] and p.poll() is None
            p.stdin.write(data[first_end:first_end+8]);assert not sel.select(.12)
            p.stdin.close();assert p.wait(5)==1 and p.stdout.read()==b''
    finally:
        if p.poll() is None:p.kill();p.wait()
    return {'refused_file_and_pipe':True,'held_writer_first_spectrum_bytes':cap}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',required=True,type=Path)
    p.add_argument('--samples',type=Path,required=True);p.add_argument('--gold',type=Path,required=True,help='Directory containing the stock coefficient observer JSONL files')
    p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true');a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    binary=build(out,a.native.resolve(),a.cc,a.sanitize);samples=a.samples.resolve();items=sorted([*samples.glob('*.mp3'),*samples.glob('mp3-conformance/*.bit'),*samples.glob('mpegaudio/*.mp3')])
    assert items;result={'sanitized':a.sanitize,'inputs':[compare(binary,f,a.gold/(f.stem+'.jsonl')) for f in items]}
    result['boundaries']=negatives(binary,samples/'mpeg1-joint-crc.mp3',out)
    (out/'spectrum-results.json').write_text(json.dumps(result,indent=2)+'\n');print('matched',len(items),'files and pipes')

if __name__=='__main__':main()
