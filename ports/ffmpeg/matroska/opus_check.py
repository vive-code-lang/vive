"""Grade checked Matroska A_OPUS against FFmpeg Matroska/Ogg and a packet-only decoder."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from matroska.check import ABSENT, block, cluster, compare, document, element, lace_wire, uint
from matroska.codec_check import build_oracle
from matroska.command_check import check_refusal
from matroska.padding_check import signed
from matroska.stream_check import copy_args, held, rows
from pipe_test import pipe_output
from remux.check import good, probe, same


def make(stock,work):
    fixtures={}
    for name,channels,count,latency in (("mono-short",1,1001,"20"),("stereo-standard",2,48017,"20"),
                                        ("mono-short-packets",1,12017,"2.5"),("stereo-ten-ms",2,96013,"10")):
        pcm=work/(name+".s16")
        pcm.write_bytes(b"".join(struct.pack("<h",((n*871+c*6301)%58003)-29001)
                                for n in range(count) for c in range(channels)))
        for mux,suffix in (("matroska",".mkv"),("ogg",".ogg")):
            good([stock,"-v","error","-y","-f","s16le","-ar","48000","-ac",str(channels),"-i",pcm,
                  "-map","0:a:0","-c:a","opus","-strict","experimental","-opus_delay",latency,"-f",mux,work/(name+suffix)])
        fixtures[name]=work/(name+".mkv")
    return fixtures


def ogg_granules(path):
    wire=path.read_bytes(); pos=0; count=0; pages=[]
    while pos<len(wire):
        assert wire[pos:pos+4]==b"OggS"
        laces=wire[pos+26]; sizes=wire[pos+27:pos+27+laces]
        count+=sum(n<255 for n in sizes)
        pages.append((int.from_bytes(wire[pos+6:pos+14],"little",signed=True),count,wire[pos+5]))
        pos+=27+laces+sum(sizes)
    assert pos==len(wire) and pages[-1][2]&4
    return pages


def authored(header,units,*,rate=48000,channels=2,delay=2500000,seek=80000000,mode=0,
             discard=0,track_offset=0,seek_out_rate=None):
    audio=(uint(0x9f,channels)+element(0xb5,struct.pack(">d",rate))+
           (element(0x78b5,struct.pack(">d",seek_out_rate)) if seek_out_rate is not None else b""))
    elems=uint(0xd7,5)+uint(0x83,2)+element(0x86,b"A_OPUS")+uint(0x9c,1)+element(0x63a2,header)+element(0xe1,audio)
    if delay is not None: elems+=uint(0x56aa,delay)
    if seek is not None: elems+=uint(0x56bb,seek)
    if track_offset: elems+=uint(0x537f,track_offset)
    tr=element(0xae,elems)
    first=element(0xa3,block(5,0,128,units[0]))
    tail=units[1:4] if mode else units[1:2]
    if mode==2: tail=[tail[0]]*len(tail)
    body=(lace_wire(tail,mode) if mode else tail[0])
    group=element(0xa0,element(0xa1,block(5,20,mode<<1,body))+uint(0x9b,20*len(tail))+
                  (signed(discard) if discard else b""))
    return document(tr,cluster(first+group,time=0),scale=1000000)


def stock_packets(stock,path):
    return json.loads(good([stock.with_name("ffprobe"),"-v","error","-show_streams","-show_packets","-of","json",path]).stdout)


def grade(stock,probe_app,client,decoder,timing,path,*,seek,ogg=None):
    totals=compare(probe_app,stock,path,decode=False)
    wire=path.read_bytes(); m=rows(probe_app,path,stream=False,all_tracks=True)
    stream=rows(probe_app,path,stream=True,all_tracks=True)
    if stream['header'][0][0]==ABSENT: stream['header'][0][0]=len(wire)
    same('file/pipe Opus track and packet clocks',stream,m)
    t,=m['track']; cfg=wire[t[11]:t[11]+t[12]]; n,skip,orig,gain,_=struct.unpack('<BHIhB',cfg[9:])
    same('raw initialization', (t[5],t[6]), (t[11],t[12]))
    same('source decoded configuration',(t[3],t[4],t[9]),(48000,n,7))
    media=stock_packets(stock,path); packets=media['packets']; field=media['streams'][0]
    same('native channel/rate', (field['channels'],int(field['sample_rate'])),(n,48000))
    same('one initial skip, independent header/stream',m['delay'][0][3],field.get('initial_padding',0))
    same('declared skip',skip,m['delay'][0][3]); same('seek preroll ns/samples',m['preroll'][0][1:],list(seek))
    native_timing=[list(map(int,line.split())) for line in good([timing,path]).stdout.splitlines()]
    same('seek preroll in actual FFmpeg demuxer',native_timing[0][1:],[skip,seek[1]])
    same('registered decoder sample clock',native_timing[1][0],48000)
    side={r[1]:r[2:] for r in m['trim']}; coded={r[1]:r[2] for r in m['coded']}; envelope=bytearray(struct.pack('<I',len(cfg))+cfg)
    raw=[]; trims=[]; samples=[]
    for rec,p in zip(m['packet'],packets):
        at,size=rec[7:9]; payload=wire[at:at+size]; raw.append(payload); samples.append(coded[at])
        theirs=next((x for x in p.get('side_data_list',[]) if x.get('side_data_type')=='Skip Samples'),None)
        ours=side.get(at);same('skip/discard side data presence',ours is not None,theirs is not None)
        leading,trailing=(theirs['skip_samples'],theirs['discard_padding']) if theirs else (0,0)
        if ours: same('per-original-lace sample trims',ours[:2],[leading,trailing])
        trims.append([leading,trailing]);envelope.extend(struct.pack('<III',size,leading,trailing)+payload)
    same('all physical frames counted',len(samples),len(packets))
    from_units=pipe_output([decoder,'opus','0','0'],envelope)
    baseline=good([stock,'-v','error','-i',path,'-map','0:a:0','-c:a','pcm_f32le','-f','f32le','-']).stdout
    same('independent Opus decoder fed only checked initialization, units and trims',from_units,baseline)
    upstream=good(copy_args(stock,path,'-','data-a')).stdout
    same('named Matroska input',good(copy_args(client,path,'-','data-a')).stdout,upstream)
    same('real input and output pipes',pipe_output(copy_args(client,'pipe:0','pipe:1','data-a'),wire),upstream)
    same('all packet bytes',b''.join(raw),upstream)
    desc={"packets":totals['packets'],"payload_bytes":len(upstream),"decoded_bytes":len(baseline),"channels":n,
          "head_input_rate":orig,"gain_q8":gain,"codec_delay_ns":m['delay'][0][1],"seek_preroll_ns_samples":seek,
          "first_pts":packets[0].get('pts'),"last_pts":packets[-1].get('pts'),"coded_duration_samples":sum(samples),
          "packet_sample_sizes":sorted(set(samples)),"leading_trim":sum(v[0] for v in trims),"trailing_trim":sum(v[1] for v in trims)}
    if ogg:
        ref=probe(stock.with_name('ffprobe'),ogg,nofill=True)
        same('independently encoded Ogg packet payloads',[p['data'] for p in ref['packets']],raw)
        ogg_pcm=good([stock,'-v','error','-i',ogg,'-map','0:a:0','-c:a','pcm_f32le','-f','f32le','-']).stdout
        same('pinned Ogg and Matroska decoders',ogg_pcm,baseline)
        pages=ogg_granules(ogg); playable=len(baseline)//(4*n)
        same('actual final granule minus preskip to audible samples',pages[-1][0]-skip,playable)
        same('checked code lengths less original Matroska trim',sum(samples)-sum(a+b for a,b in trims),playable)
        # Every nonterminal page granule lands at the end of its last completed audio packet.
        for granule,count,flags in pages:
            if count>2 and not flags&4: same('interior physical page endpoint',granule,sum(samples[:count-2]))
        desc.update(ogg_pages=len(pages),ogg_end_granule=pages[-1][0],decoded_samples_per_channel=playable)
    return desc


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('stock-build','probe','client','work','report'): parser.add_argument('--'+name,type=Path,required=True)
    a=parser.parse_args(); a.work.mkdir(parents=True,exist_ok=True); stock=a.stock_build/'ffmpeg'
    cases=make(stock,a.work); decoder=build_oracle(a.stock_build,a.work)
    timing=build_oracle(a.stock_build,a.work,source=Path(__file__).with_name('opus_track_oracle.c'),name='stock-opus-track')
    results={n:grade(stock,a.probe,a.client,decoder,timing,p,seek=(80000000,3840),ogg=p.with_suffix('.ogg')) for n,p in cases.items()}
    seed=cases['stereo-standard'];obs=probe(stock.with_name('ffprobe'),seed,nofill=True); original=rows(a.probe,seed,stream=False,all_tracks=True)['track'][0]
    wire=seed.read_bytes(); head=wire[original[11]:original[11]+original[12]]; units=[p['data'] for p in obs['packets'][:4]]
    for name,mode,ns in (('xiph-tail',1,1000000),('fixed-head',2,-1000000),('ebml-half-sample',3,10417)):
        p=a.work/(name+'.mkv');p.write_bytes(authored(head,units,mode=mode,seek=500000,discard=ns))
        results[name]=grade(stock,a.probe,a.client,decoder,timing,p,seek=(500000,24))
    remapped=bytearray(head);remapped[12:16]=struct.pack('<I',24000);remapped[16:18]=struct.pack('<h',-512)
    for name,seek_ns,seek_out,seek_samples in (('input-rate-gain',80000000,None,1920),('output-rate',80000000,48000,3840),('no-seek-preroll',None,None,0)):
        p=a.work/(name+'.mkv'); p.write_bytes(authored(remapped,units,rate=24000,seek=seek_ns,seek_out_rate=seek_out))
        results[name]=grade(stock,a.probe,a.client,decoder,timing,p,seek=(seek_ns or 0,seek_samples))
    bad_header={"version":(8,16),"channel-count":(9,3),"layout":(9,1),"mapping-family":(18,1),"signature":(0,0),"head-rate":(12,0)}
    bad={}
    for name,(pos,val) in bad_header.items():
        delta=bytearray(head); delta[pos]=val if val!=head[pos] else 1
        bad[name]=(authored(delta,units),'selection')
    for name,wire,stage in (("missing-delay",authored(head,units,delay=None),'selection'),
                            ("mismatched-delay",authored(head,units,delay=3000000),'selection'),
                            ("nonzero-track-offset",authored(head,units,track_offset=1),'selection'),
                            ("preroll-sample-overflow",authored(head,units,seek=1<<62),'track timing'),
                            ("late-invalid-packet",authored(head,[units[0],b'\x83\x41\5z',*units[2:]],mode=1),'Opus packet')):
        bad[name]=(wire,stage)
    sentinel=b'keep existing named output'; dest=a.work/'untouched.data';dest.write_bytes(sentinel)
    for name,(wire,stage) in bad.items():
        for argv,diag in (([a.probe,'--stream','-'],stage+' refused'),(copy_args(a.client,'-',dest,'data-a'),'Matroska '+stage+' refused')):
            p=subprocess.run(argv,input=wire,capture_output=True,timeout=10);check_refusal(argv,p,diag.encode())
        same('named destination survived '+name,dest.read_bytes(),sentinel)
    # Only the preceding valid block may have reached this pipe; no earlier
    # lace from the failing block is observable even when its first AU is good.
    bad_lace=authored(head,[units[0],units[1],b'\x83\x41\5z',units[3]],mode=1)
    argv=copy_args(a.client,'-','-','data-a');p=subprocess.run(argv,input=bad_lace,capture_output=True,timeout=10)
    same('complete previous block escaped on late failure',(p.returncode,p.stdout),(1,units[0])); assert b'Matroska Opus packet refused' in p.stderr and b'Sanitizer' not in p.stderr
    producer=held(a.client,a.probe,stock,seed,'data-a')
    report={'cases':results,'refusals':list(bad),'late_malformed_lace_prefix_bytes':len(units[0]),'producer':producer}
    a.report.write_text(json.dumps(report,indent=2)+'\n'); print(f'{len(results)} Opus files, {len(bad)} refusals, cross-container granules and a live producer passed')


if __name__=='__main__': main()
