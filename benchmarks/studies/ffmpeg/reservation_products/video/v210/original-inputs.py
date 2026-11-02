"""Derive both endian wire representations and native source planes from the literal FATE frame."""
from pathlib import Path
import json,subprocess,struct,sys,os
r=Path('/tmp/vive-r49-v210');sys.path.insert(0,str(r/'operators'));from build import get
movie=r/'fate/v210/v210_720p-partial.avi';assert movie.stat().st_size==3145728
for o in ('official','git'):
    d=r/o/'timing/inputs';d.mkdir(parents=True,exist_ok=True);_,cfg,env=get(o);exe=r/o/'stock/ffmpeg';base=[exe,'-nostdin','-v','error','-threads','1','-i',movie,'-frames:v','1','-threads','1'];rows={}
    for w,h in [(1280,720),(350,288),(26,7)]:
        for depth,fmt in [(8,'yuv422p'),(10,'yuv422p10le')]:
            name=f'{w}x{h}-planes{depth}';cmd=[*base,'-vf',f'scale={w}:{h}','-pix_fmt',fmt,'-c:v','rawvideo','-f','rawvideo','pipe:1'];p=subprocess.run(cmd,capture_output=True,env=env,check=True);assert len(p.stdout)==2*w*h*(1 if depth==8 else 2);(d/name).write_bytes(p.stdout);rows[name]=len(p.stdout)
        name=f'{w}x{h}-v210';cmd=([*base,'-c:v','copy','-f','rawvideo','pipe:1'] if w==1280 else [*base,'-vf',f'scale={w}:{h}','-pix_fmt','yuv422p10le','-c:v','v210','-f','rawvideo','pipe:1']);p=subprocess.run(cmd,capture_output=True,check=True,env=env);(d/name).write_bytes(p.stdout);rows[name]=len(p.stdout);assert len(p.stdout)==((w+47)//48)*128*h
        # The BE extension has no FFmpeg encoder. Preserve the literal planar
        # sample values, pack each three fields from bit 22 and carry over rows.
        planes=(d/f'{w}x{h}-planes10').read_bytes();words=memoryview(planes).cast('H');luma=w*h;chroma=luma//2;out=bytearray();pending=[]
        for k in range(chroma):
            pending.extend([words[luma+k],words[2*k],words[luma+chroma+k],words[2*k+1]])
            while len(pending)>=3:
                a,b,c=pending[:3];del pending[:3];out.extend(struct.pack('>I',a<<22|b<<12|c<<2))
        if pending:
            a,b,c=(pending+[0,0])[:3];out.extend(struct.pack('>I',a<<22|b<<12|c<<2))
        name=f'{w}x{h}-v210x';(d/name).write_bytes(out.ljust(((w+47)//48)*128*h,b'\0'));rows[name]=(d/name).stat().st_size
    (d/'sources.json').write_text(json.dumps({'source':str(movie),'files':rows},indent=2)+'\n');print(o,'timing source',rows,flush=True)
