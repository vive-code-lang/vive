"""Compare every MP3 Huffman selection against the pinned decoder's real VLC tables."""
import argparse
import json
from pathlib import Path
import random
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE))
from huffman_tablegen import codebooks


def corpus(source, out):
    books,mapping=codebooks((source/'libavcodec/mpegaudiodec_common.c').read_text())
    rng=random.Random(214067)
    with out.open('wb') as f:
        def emit(book, pos, limit, n, bits):
            data=int((bits+'0'*64)[:64],2).to_bytes(8,'big')
            f.write(bytes([book,pos,limit,n])+data)
        for book,(group,lin) in enumerate(mapping):
            words=books[group-1] if group else [(0,0,0)]
            for code,length,symbol in words:
                for pos in (0,3,7):
                    pre='1'*pos+(f'{code:0{length}b}' if length else '')
                    components=[symbol>>4,symbol&15] if book<32 else [int(bool(symbol&(8>>i))) for i in range(4)]
                    for polarity in (0,1):
                        bits=pre
                        for j,component in enumerate(components):
                            if component==15 and lin:
                                bits+=f'{(1<<lin)-1 if polarity else 0:0{lin}b}'
                            if component:bits+=str((polarity+j)%2)
                        n=(len(bits)+7)//8
                        for limit in {len(bits),max(0,len(bits)-1),max(0,len(pre)-1),pos}:
                            emit(book,pos,limit,n,bits)
                        if n:emit(book,pos,len(bits),n-1,bits)
        for book in range(34):
            for _ in range(160):
                data=f'{rng.getrandbits(64):064b}'
                emit(book,rng.randrange(8),rng.randrange(65),rng.randrange(9),data)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',required=True,type=Path)
    p.add_argument('--ffmpeg-source',required=True,type=Path);p.add_argument('--ffmpeg-build',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path);p.add_argument('--cc',default='cc');p.add_argument('--sanitize',action='store_true');a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    native=a.native.resolve();build=a.ffmpeg_build.resolve();source=a.ffmpeg_source.resolve();generated=[]
    for proc in ('mp3_huff_code','mp3_huff_pair','mp3_huff_quad'):
        c=out/(proc+'.c');generated.append(c)
        with c.open('wb') as f:subprocess.run([native,'export',HERE/'huffman.vive',proc,'vive_'+proc],stdout=f,check=True)
    exe=out/'huffman-probe'; flags=['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'] if a.sanitize else ['-O2']
    subprocess.run([a.cc,*flags,'-I',ROOT/'core/runtime','-I',build,'-I',source,HERE/'huffman_probe.c',*generated,
        build/'libavcodec/libavcodec.a',build/'libavutil/libavutil.a','-lm','-pthread','-o',exe],check=True)
    cases=out/'cases.bin';corpus(source,cases)
    with cases.open('rb') as f: data=json.loads(subprocess.check_output([exe],stdin=f))
    assert data['records']==cases.stat().st_size//12
    data['sanitized']=a.sanitize; (out/'huffman-check.json').write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))

if __name__=='__main__':main()
