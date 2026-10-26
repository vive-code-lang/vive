"""Compare the standalone probe with registered FFprobe on physical AIFF inputs."""
import json
import struct
import subprocess

from aiff.check import CASES, TAGS, chunk, command, form, samples, split_form


def check_aiff(run,app,stock,ffmpeg,work,writer=None):
    files=[]
    for fmt,ch,rate,n in CASES:
        label=f"aiff-{fmt}-{ch}-{rate}-{n}"
        path=work/(label+".aiff")
        pcm=samples(fmt,ch,n)
        subprocess.run(command(ffmpeg,"pipe:0",path,fmt,"aiff",rate=rate,channels=ch,tags=TAGS),input=pcm,check=True)
        files.append(path)
    def add(name,body):
        path=work/(name+".aiff");path.write_bytes(body);files.append(path);return path
    pcm=dict(split_form(files[0].read_bytes()))
    common=chunk(b"COMM",pcm[b"COMM"])
    sound=chunk(b"SSND",struct.pack(">II",3,29)+b"ofs"+pcm[b"SSND"][8:])
    filler=chunk(b"JUNK",b"abc",b"\xcc")
    add("sound-offset",form(b"AIFF",[filler,common,sound]))
    before=add("sound-before-common",form(b"AIFF",[sound,filler,common]))
    add("post-sound-labels",form(b"AIFF",[common,chunk(b"ANNO",b"first"),sound,
                                         chunk(b"AUTH",b"author"),chunk(b"NAME",b"late"),chunk(b"ANNO",b"last")]))
    three=dict(split_form(files[2].read_bytes()))
    add("post-sound-layout",form(b"AIFF",[chunk(key,three[key]) for key in (b"COMM",b"SSND",b"CHAN")]))
    compressed=dict(split_form(files[4].read_bytes()))
    for tag,fmt,bits in ((b"twos","s16be",16),(b"NONE","s24be",24),(b"in24","s24be",24),(b"in32","s32be",32)):
        comm=struct.pack(">HIH",1,5003,bits)+compressed[b"COMM"][8:18]+tag+b"\x03PCM"
        add(tag.decode()+"-fourcc",form(b"AIFC",[chunk(b"FVER",compressed[b"FVER"]),chunk(b"COMM",comm),
                                               chunk(b"SSND",bytes(8)+samples(fmt,1,5003))]))
    base=files[1].read_bytes();snd=base.index(b"SSND")+4;frames=base.index(b"COMM")+10
    for name,parent,sound_bytes,count in (("open-form",0xffffffff,None,None),("open-sound",None,0xffffffff,None),
                                         ("open-both-undeclared",0xffffffff,0xffffffff,0),("undeclared-frames",None,None,0)):
        data=bytearray(base)
        for at,value in ((4,parent),(snd,sound_bytes),(frames,count)):
            if value is not None: data[at:at+4]=struct.pack(">I",value)
        add(name,data)
    count_only=bytearray(dict(split_form(base))[b"COMM"]);count_only[2:6]=bytes(4)
    for n in (1,4097,4101):
        add(f"fractional-sample-{n}",form(b"AIFF",[chunk(b"COMM",count_only),chunk(b"SSND",bytes(8+n))]))
    if writer:
        raw=samples("s24be",3,913)
        finite=subprocess.check_output(command(writer,"pipe:0","pipe:1","s24be","aiff",rate=48000,channels=3,tags=TAGS,finite=True),input=raw)
        assert finite==files[2].read_bytes(), "finite output must match the seekable stock mux"
        add("native-finite-pipe",finite)
    refused=[]
    for fmt,ch,rate,n in (CASES[0],CASES[2]):
        raw=samples(fmt,ch,n)
        body=subprocess.check_output(command(ffmpeg,"pipe:0","pipe:1",fmt,"aiff",rate=rate,channels=ch,tags=TAGS),input=raw)
        path=work/f"native-unknown-{fmt}.aiff"; path.write_bytes(body);assert body[4:8]==bytes(4)
        refused.append(path)
    variants=(("json",["-show_format","-show_streams","-show_packets","-show_chapters","-show_error"]),
              ("json",["-show_data","-count_packets","-show_entries","packet=pts,dts,duration,size,pos,flags,data:stream=index,codec_name,nb_frames,nb_read_packets,extradata"]),
              ("default",["-show_format","-show_streams","-show_packets"]),("compact",["-show_streams","-show_packets","-show_format"]),
              ("csv",["-show_entries","format_tags:stream=codec_name,codec_tag_string,channel_layout,duration_ts:packet=pts,size,pos"]),
              ("flat",["-show_format","-show_streams","-show_packets"]),("ini",["-show_format","-show_streams","-show_packets"]))
    comparisons=0;rows=[]
    for path in files:
        row={"file":path.name}
        for pipe in (False,True):
            for i,(style,args) in enumerate(variants):
                got,expected=(run(e,args,path,pipe,style) for e in (app,stock))
                a,b=got.stdout,expected.stdout
                if style=="json": a,b=json.loads(a),json.loads(b)
                if (got.returncode,a)!=(expected.returncode,b):
                    if isinstance(a,bytes):
                        at=next((i for i,(l,r) in enumerate(zip(a,b)) if l!=r),min(len(a),len(b)))
                        detail=(at,a[max(0,at-55):at+65],b[max(0,at-55):at+65])
                    else:
                        detail=(repr(a)[:850],repr(b)[:850])
                    raise AssertionError((path.name,pipe,args,style,got.returncode,expected.returncode,detail))
                if i==0:
                    count=len(a.get("packets",[])); row["pipe_packets" if pipe else "file_packets"]=count
                comparisons+=1
            if path==before and pipe: assert got.returncode!=0
            else: assert got.returncode==0
        rows.append(row)
    for path in refused:
        for pipe in (False,True):
            args=["-show_format","-show_streams","-show_packets"]
            for exe in (app,stock):
                result=run(exe,args,path,pipe)
                assert result.returncode!=0 and json.loads(result.stdout)=={},(exe,path,pipe)
            comparisons+=1
    return {"comparisons":comparisons,"cases":rows,"writers":[style for style,_ in variants],
            "native_placeholder_files":[p.name for p in refused],"finite_writer_tested":bool(writer)}
