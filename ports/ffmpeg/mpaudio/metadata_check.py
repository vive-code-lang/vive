"""Compare checked Xing/Info and audible sample intervals with the pinned raw demuxer."""
import argparse
import ctypes as C
import json
from pathlib import Path
import struct
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from frame_check import ROOT,U,P,SENTINEL,header


def load(native,out,cc):
    names=[('metadata','mp3_stream_tag'),('metadata','mp3_present'),('metadata','mp3_clock'),('packet','mpa_prefix')]
    srcs=[]
    for mod,name in names:
        c=out/(name+'.c');srcs.append(c)
        with c.open('wb') as f: sp.run([native,'export',HERE/(mod+'.vive'),name,'vive_'+name],stdout=f,check=True)
    path=out/'metadata.so';sp.run([cc,'-O2','-fPIC','-shared','-I',ROOT/'core/runtime',*srcs,'-o',path],check=True)
    lib=C.CDLL(str(path.resolve())); w=C.POINTER(U);n=C.c_size_t
    for name,types in [('mp3_stream_tag',[P,n,U,U,P,n,w]),('mp3_present',[U,U,U,U,U,w,w]),
                       ('mp3_clock',[U,U,w]),('mpa_prefix',[P,n,P,n,w,w])]:
        fun=getattr(lib,'vive_'+name);fun.restype=C.c_bool;fun.argtypes=types
    return lib


def tag(lib,src,seek,size,cap=48):
    out=(C.c_uint8*56)(*([0xa1]*56)); skip=U(SENTINEL)
    ok=lib.vive_mp3_stream_tag(src,len(src),seek,size,C.byref(out,4),cap,C.byref(skip))
    assert bytes(out[:4])==bytes(out[-4:])==b'\xa1'*4
    if not ok:
        assert bytes(out)==b'\xa1'*56 and skip.value==SENTINEL
        return None
    return skip.value,struct.unpack('<8I2Q',bytes(out[4:52]))


def physical(lib,data):
    pos=0;buf=C.create_string_buffer(48);rows=[]
    while pos<len(data):
        kind=U();size=U();prefix=data[pos:pos+10]
        assert lib.vive_mpa_prefix(prefix,len(prefix),buf,48,C.byref(kind),C.byref(size))
        if kind.value==1:rows.append((pos,min(len(data)-pos,size.value),struct.unpack('<12I',buf.raw)))
        pos+=size.value
    return rows


def present(lib,sample,count,leading,first,last):
    off=U(SENTINEL);out=U(SENTINEL)
    ok=lib.vive_mp3_present(sample,count,leading,first,last,C.byref(off),C.byref(out))
    if not ok:
        assert (off.value,out.value)==(SENTINEL,SENTINEL)
        return None
    return off.value,out.value


def clock(lib,samples,rate):
    out=U(SENTINEL)
    if not lib.vive_mp3_clock(samples,rate,C.byref(out)):
        assert out.value==SENTINEL
        return None
    return out.value


def check_direct(lib):
    def fixture(mark,flags,name=b'LAME3.100'):
        data=bytearray(417);data[:4]=header();p=36;data[p:p+8]=mark+flags.to_bytes(4,'big');p+=8
        if flags&1:data[p:p+4]=(10).to_bytes(4,'big');p+=4
        if flags&2:data[p:p+4]=(4170).to_bytes(4,'big');p+=4
        if flags&4:data[p:p+100]=bytes(range(100));p+=100
        if flags&8:data[p:p+4]=(75).to_bytes(4,'big');p+=4
        data[p:p+9]=name;data[p+21:p+24]=((576<<12)|900).to_bytes(3,'big');return bytes(data)
    for mark,kind in ((b'Xing',1),(b'Info',2)):
        for flags in range(1,16):
            data=fixture(mark,flags);skip,row=tag(lib,data,1,4170)
            frames=10 if flags&1 else 0; declared=4170 if flags&2 else 0
            assert (skip,row)==(417 if frames or declared else 0,(kind if frames or declared else 0,
                frames,declared,1,576,900,1105,1152,frames*1152-1476 if frames else 0,frames*1152-371 if frames else 0))
    regular=fixture(b'Xing',3)
    assert tag(lib,regular,1,4170+4+260)[1][1]==10
    assert tag(lib,regular,1,4170+4+261)[1][1]==0
    assert tag(lib,regular,0,0)[1][1]==0
    assert tag(lib,fixture(b'Xing',1),0,0)[1][1]==10
    assert tag(lib,fixture(b'Info',3,b'unknown!!'),1,4170)[1][3:7]==(0,0,0,0)
    v=bytearray(417);v[:4]=header();v[36:54]=struct.pack('>4sHHHII',b'VBRI',1,0,0,4170,10)
    assert tag(lib,bytes(v),1,4170)==(417,(3,10,4170,0,0,0,0,1152,11520,0))
    v[41]=2;assert tag(lib,bytes(v),1,4170)[0]==0
    for invalid in [b'',header(layer=2),regular[:42],regular[:47],regular[:51],regular[:56],regular[:68],regular[:74]]:
        assert tag(lib,invalid,1,4170) is None
    assert tag(lib,regular[:39],1,4170)[0]==0  # No complete Xing marker.
    assert tag(lib,regular[:53],1,4170)[1][3:7]==(0,0,0,0)  # No complete encoder name.
    assert tag(lib,regular,1,4170,47) is None and tag(lib,regular,2,4170) is None
    assert present(lib,2**64-1,1,0,0,0) is None
    assert clock(lib,2**64-1,44100) is None and clock(lib,15,0) is None
    return {'xing_info_optional_flag_combinations':30,'vbri_versions':2,'bounded_publication':'passed'}


def real(lib,probe,samples):
    result=[]
    for path in sorted([*samples.glob('*.mp3'),*samples.glob('mp3-conformance/*.bit'),*samples.glob('mpegaudio/*.mp3')]):
        data=path.read_bytes();ro=physical(lib,data)
        for pipe in (False,True):
            cmd=[probe,'-v','error','-f','mp3','-i','pipe:0' if pipe else path,'-show_packets','-show_frames','-show_streams',
                 '-show_entries','stream=start_pts,duration_ts,time_base,sample_rate:packet=pos,size,pts,duration:packet_side_data=side_data_type,skip_samples,discard_padding:frame=pts,nb_samples,pkt_pos','-of','json']
            result_json=json.loads(sp.run(cmd,input=data if pipe else None,capture_output=True,check=True,timeout=15).stdout)
            st=result_json['streams'][0];events=result_json['packets_and_frames'];pkts=[x for x in events if x['type']=='packet'];dec=[x for x in events if x['type']=='frame']
            offset,size,fields=ro[0];skip,t=tag(lib,data[offset:offset+size],int(not pipe),len(data)-offset)
            kind,frames,_,_,_,_,leading,spf,duration,first=t
            assert st['time_base']=='1/14112000' and int(st['start_pts'])==clock(lib,leading,fields[1])
            if frames: assert int(st['duration_ts'])==clock(lib,duration,fields[1])
            physical_packets=ro[int(bool(skip)):];assert len(physical_packets)==len(pkts)
            expected=[];sample=0;last_discard=0
            for (pos,size,head),pkt in zip(physical_packets,pkts,strict=True):
                hz=head[1];count=head[3]
                assert (int(pkt['pos']),int(pkt['size']),int(pkt['pts']),int(pkt['duration']))==(pos,size,clock(lib,sample,hz),clock(lib,count,hz))
                off,n=present(lib,sample,count,leading,first,frames*spf)
                side=pkt.get('side_data_list',[{}])[0]
                assert side.get('skip_samples',0)==(leading if sample==0 else 0)
                tail=max(0,min(count,sample+count-first)) if first and sample<frames*spf else 0
                assert side.get('discard_padding',0)==tail,(path,pipe,sample,tail,side)
                last_discard+=tail
                if n:expected.append((pos,clock(lib,sample+off,hz),n))
                sample+=count
            actual=[(int(x['pkt_pos']),int(x['pts']),x['nb_samples']) for x in dec]
            assert expected==actual,(path,pipe,expected[:2],actual[:2],expected[-2:],actual[-2:])
            result.append({'input':path.name,'origin':'pipe' if pipe else 'file','tag':kind,'packets':len(pkts),
                           'frames':len(dec),'samples':sum(x[2] for x in actual),'leading_skip':leading,'trailing_discard':last_discard})
    assert result
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--native',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--samples',type=Path,required=True);p.add_argument('--ffprobe',type=Path,required=True);p.add_argument('--cc',default='cc');a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);lib=load(a.native.resolve(),out,a.cc)
    result={'direct':check_direct(lib),'streams':real(lib,a.ffprobe.resolve(),a.samples.resolve())};(out/'metadata.json').write_text(json.dumps(result,indent=2)+'\n');print('matched',len(result['streams']),'checked presentations')

if __name__=='__main__':main()
