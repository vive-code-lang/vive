"""Compare registered encoder cookies and individual packets on iTunes, original PCM and Apple-authored inputs."""
import argparse,platform,json,os,re,struct,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parents[1]))
from alac.decoder.fixtures import unhex
from alac.decoder.media import apple_decode,presentation,reference_wav


def packet_stream(app,path):
    cmd=[app/'ffprobe','-v','error','-select_streams','a:0','-show_entries','stream=extradata:packet=size','-show_data','-of','json',path]
    info=json.loads(subprocess.check_output(cmd));cfg=unhex(info['streams'][0]['extradata']);sizes=[int(p['size']) for p in info['packets']]
    wire=subprocess.check_output([app/'ffmpeg','-nostdin','-v','error','-i',path,'-map','0:a:0','-c:a','copy','-f','data','pipe:1'])
    assert len(wire)==sum(sizes),(path,len(wire),sum(sizes));packets=[];pos=0
    for size in sizes:packets.append(wire[pos:pos+size]);pos+=size
    return cfg,packets


def encode(ff,src,target,level,cpu='auto',fmt='caf',stdin=False,stdout=False):
    cmd=[ff,'-nostdin','-y','-v','error','-threads','1']
    if cpu!='auto':cmd+=['-cpuflags',cpu]
    cmd+=['-i','pipe:0' if stdin else src,'-map','0:a:0','-c:a','alac','-compression_level',str(level),'-map_metadata','-1','-fflags','+bitexact','-flags:a','+bitexact']
    if fmt=='mp4':cmd+=['-movflags','frag_keyframe+empty_moov' if stdout else '+faststart']
    cmd+=['-f',fmt,'pipe:1' if stdout else target]
    with target.open('wb') if stdout else open(os.devnull,'wb') as out:
        p=subprocess.run(cmd,input=src.read_bytes() if stdin else None,stdout=out,stderr=subprocess.PIPE)
    notes=re.sub(rb' @ 0x[0-9a-fA-F]+\]',b']',p.stderr).decode(errors='replace').splitlines()
    return p.returncode,notes


def grade(a):
    a.work.mkdir(parents=True,exist_ok=True);apps=[a.build/'stock',a.build/'vive',a.hooks or a.build/'hooks/vive'];probe=apps[0];sources=[];inputs=[]
    cfg,pkts=packet_stream(probe,a.original);pcm=apple_decode(a.apple,cfg,pkts)
    assert len(pkts)==128 and len(pcm)==2097108;pcm,pad,trim=presentation(probe/'ffprobe',a.original,pcm,a.apple,False)
    sources.append(('iTunes',a.original,pcm));inputs.append(dict(file=a.original.name,origin='original iTunes M4A',packets=len(pkts),depth=cfg[17],pcm=len(pcm),padding=pad,trim=trim))
    for src in a.reference:
        simple=a.work/(src.stem+'-pcm.wav');pcm,depth=reference_wav(src,simple);sources.append(('wav'+str(depth),src,pcm));inputs.append(dict(file=src.name,origin='original FATE PCM',depth=depth,pcm=len(pcm)))
        vendor=a.work/(src.stem+'-apple.caf');subprocess.run([a.convert,simple,vendor],capture_output=True,check=True);cfg,pkts=packet_stream(probe,vendor);assert apple_decode(a.apple,cfg,pkts)==pcm
        native,pad,trim=presentation(probe/'ffprobe',vendor,pcm,a.apple,False);sources.append(('apple'+str(depth),vendor,native));inputs.append(dict(file=vendor.name,origin='Apple encoder from original FATE PCM',packets=len(pkts),depth=depth,pcm=len(native),padding=pad,trim=trim))
    cases=[]
    for label,src,pcm in sources:
        cells=[(level,cpu,'caf',False,False) for level in (0,1,2) for cpu in (('auto','0','sse2','avx2') if level==2 and platform.machine() in ('x86_64','AMD64') and not label.startswith('apple') else ('auto',))]
        cells += [(2,'auto',fmt,pipe_in,pipe_out) for fmt,pipe_in,pipe_out in (('mp4',False,False),('mp4',False,True),('matroska',False,True),('matroska',True,True),('caf',True,True))]
        for level,cpu,fmt,pipe_in,pipe_out in cells:
            baseline=None;status=None
            for app in apps:
                path=a.work/(app.parent.name+'-'+app.name+'-most-recent.'+fmt);rc,notes=encode(app/'ffmpeg',src,path,level,cpu,fmt,pipe_in,pipe_out)
                if status is None:status=(rc,notes)
                else:assert status==(rc,notes),(label,fmt,pipe_in,pipe_out,status,rc,notes)
                if rc or notes:continue
                wire=packet_stream(probe,path)
                if baseline is None:
                    baseline=wire;decoded=apple_decode(a.apple,*wire);assert decoded==pcm,(label,fmt,pipe_in,len(decoded),len(pcm))
                else:assert wire==baseline,(label,fmt,pipe_in,pipe_out,level,cpu)
            if baseline is None:
                notes=' '.join(status[1]);caf_pipe=fmt=='caf' and pipe_out and 'not supported on non seekable output' in notes
                apple_pipe=label.startswith('apple') and pipe_in and 'Error opening input' in notes
                assert (label=='iTunes' and pipe_in and notes) or apple_pipe or caf_pipe,(label,level,cpu,fmt,status)
                packet_count=encoded=raw=0
            else:
                _,packets=baseline;packet_count=len(packets);encoded=sum(map(len,packets));raw=sum(bool(p[2]&2) for p in packets)
            cases.append(dict(source=label,level=level,cpu=cpu,format=fmt,stdin=pipe_in,stdout=pipe_out,rc=status[0],notes=status[1],packets=packet_count,encoded=encoded,verbatim=raw,pcm=len(pcm) if baseline else 0))
    return dict(inputs=inputs,cases=cases)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('build','work','original','report','apple','convert'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--hooks',type=Path);parser.add_argument('--reference',required=True,nargs='+',type=Path);a=parser.parse_args();r=grade(a);a.report.write_text(json.dumps(r,indent=2)+'\n');print({k:len(v) for k,v in r.items()})
