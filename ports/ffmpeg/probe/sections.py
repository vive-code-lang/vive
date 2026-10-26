"""File and pipe comparisons for chapter and error sections of the stock CLI."""
import json
import struct
import subprocess

from matroska.check import cluster, document, element, manufactured, uint


def mkv_chapters(work, original):
    _,tracks,_,audio=manufactured(work,original)
    def atom(uid,tick,end=None,title=None):
        body=uint(0x73c4,uid)+uint(0x91,tick)
        if end is not None: body+=uint(0x92,end)
        if title is not None: body+=element(0x80,element(0x85,title.encode()))
        return element(0xb6,body)
    entries=atom(11,0,title='snow 雪, "ice"')+atom(12,85000000,150000000,"second\nline")
    # An invalid end advances the demuxer's high-water timestamp; the next out-of-order start is ignored.
    entries+=atom(13,170000000,160000000)+atom(14,100000000,180000000)
    chapters=element(0x1043a770,element(0x45b9,entries))
    target=element(0x63c0,uint(0x63c4,11))
    simple=element(0x67c8,element(0x45a3,b"COMMENT")+element(0x4487,'ice | café'.encode()))
    tags=element(0x1254c367,element(0x7373,target+simple))
    packets=cluster(element(0xa3,audio),time=0,unknown=True)
    def seekhead(chapter_pos,tag_pos):
        def seek(tag,pos):
            return element(0x4dbb,element(0x53ab,tag.to_bytes(4,"big"))+element(0x53ac,pos.to_bytes(8,"big")))
        return element(0x114d9b74,seek(0x1043a770,chapter_pos)+seek(0x1254c367,tag_pos))
    prefix=element(0x1549a966,uint(0x2ad7b1,1000000))+element(0x1654ae6b,tracks)
    offset=len(prefix)+len(seekhead(0,0))+len(packets)
    positions=seekhead(offset,offset+len(chapters))
    data={"header-chapters":chapters+tags+packets,
          "late-unindexed-chapters":packets+chapters+tags,
          "late-indexed-chapters":positions+packets+chapters+tags}
    signed=element(0x1043a770,element(0x45b9,atom(1<<63,(1<<64)-100)))
    data["signed-chapter"]=signed+packets
    out=[]
    for name,sections in data.items():
        path=work/(name+".mkv")
        path.write_bytes(document(tracks,sections,scale=1000000))
        out.append(path)
    return out


def wave_chapters(work):
    def chunk(tag,data):
        return tag+struct.pack("<I",len(data))+data+bytes(len(data)&1)
    fmt=chunk(b"fmt ",struct.pack("<HHIIHH",1,1,8000,16000,2,16))
    audio=chunk(b"data",bytes(400))
    def cue(uid,tick): return struct.pack("<II4sIII",uid,0,b"data",0,0,tick)
    cuepoints=chunk(b"cue ",struct.pack("<I",3)+cue(9,120)+cue(0,5)+cue(4,80))
    def label(uid,text): return chunk(b"labl",struct.pack("<I",uid)+text.encode()+bytes(1))
    labels=chunk(b"LIST",b"adtl"+label(4,'雪 | four')+label(0,'early, "zero"')+label(9,"late\nlabel"))
    partial=chunk(b"LIST",b"adtl"+b"labl"+struct.pack("<II",63,4)+b"edge")
    invalid=chunk(b"LIST",b"adtl"+chunk(b"labl",struct.pack("<I",4)+b"\xffZ\xed\xa0\x80\xef\xbf\xbf"+bytes(1)))
    out=[]
    for name,chunks in (("invalid-utf8-label",fmt+cuepoints+invalid+audio),("overstated-label",fmt+cuepoints+partial+audio),("early-cues",fmt+cuepoints+labels+audio),("late-cues",fmt+audio+cuepoints+labels),
                        ("late-labels",fmt+cuepoints+audio+labels),("labels-before-cues",fmt+labels+cuepoints+audio)):
        path=work/(name+".wav"); path.write_bytes(b"RIFF"+struct.pack("<I",len(chunks)+4)+b"WAVE"+chunks); out.append(path)
    return out


def check_sections(run,app,stock,ffmpeg,work,original,reference):
    writers=("json","default","compact","csv")
    def compare(args,path,pipe,writer):
        got,ref=(run(exe,args,path,pipe,writer) for exe in (app,stock))
        left,right=got.stdout,ref.stdout
        if writer=="json": left,right=json.loads(left),json.loads(right)
        if got.returncode!=ref.returncode or left!=right:
            raise AssertionError((path.name,pipe,writer,args,got.returncode,ref.returncode,repr(left)[:1100],repr(right)[:1100],got.stderr[:180]))
        return right
    sections=wave_chapters(work)+mkv_chapters(work,reference)
    meta=work/"chapters.ffmeta"; meta.write_text(";FFMETADATA1\n[CHAPTER]\nTIMEBASE=1/1000\nSTART=0\nEND=52\ntitle=opening 雪\nartist=voice\n[CHAPTER]\nTIMEBASE=1/1000\nSTART=100\nEND=180\ntitle=closing\n")
    muxed=work/"muxed-chapters.mkv"
    subprocess.run([ffmpeg,"-v","error","-y","-i",original,"-f","ffmetadata","-i",meta,"-map","0","-map_chapters","1","-c","copy",muxed],check=True)
    sections.extend((muxed,original))
    projections=(["-show_chapters"],["-show_entries","chapter=id,time_base,start,start_time,end,end_time"],
                 ["-show_entries","chapter=id:chapter_tags=title,COMMENT,ARTIST"],["-show_entries","chapter_tags"],
                 ["-show_entries","format=format_name:chapter=id:packet=stream_index"])
    counts={}; comparisons=0
    for path in sections:
        counts[path.name]={}
        for pipe in (False,True):
            for opts in projections:
                for writer in writers:
                    result=compare(opts,path,pipe,writer); comparisons+=1
                    if opts==projections[0] and writer=="json": counts[path.name]["pipe" if pipe else "file"]=len(result["chapters"])
    invalid=work/"unknown.bin"; invalid.write_bytes(b"not media")
    errors=0
    for path,transports in ((invalid,(False,True)),(original,(False,True)),(work/"absent-input",(False,)),(work,(False,))):
        for pipe in transports:
            for opts in (["-show_error"],["-show_entries","error=code"],["-show_entries","error=string"]):
                for writer in writers: compare(opts,path,pipe,writer); errors+=1
    return {"chapter_comparisons":comparisons,"error_comparisons":errors,"chapter_counts":counts,
            "writers":list(writers),"chapter_projections":projections}
