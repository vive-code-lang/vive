"""Exercise physical MPEG headers and transactional Layer III side information."""
import argparse
import ctypes as C
from itertools import product
from pathlib import Path
import json
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
U = C.c_uint64
P = C.c_void_p
SENTINEL = 0x3C9B8A441
KBPS = (
    ((0,32,64,96,128,160,192,224,256,288,320,352,384,416,448),
     (0,32,48,56,64,80,96,112,128,160,192,224,256,320,384),
     (0,32,40,48,56,64,80,96,112,128,160,192,224,256,320)),
    ((0,32,48,56,64,80,96,112,128,144,160,176,192,224,256),
     (0,8,16,24,32,40,48,56,64,80,96,112,128,144,160),
     (0,8,16,24,32,40,48,56,64,80,96,112,128,144,160)))


def header(ver=3, layer=3, rate=0, bitrate=9, mode=0, ext=0, pad=0, crc=0):
    return struct.pack('>I', 0xffe00000 | ver<<19 | (4-layer)<<17 | (1-crc)<<16 |
                       bitrate<<12 | rate<<10 | pad<<9 | mode<<6 | ext<<4)


def pack_bits(fields):
    bits = ''.join(f'{value:0{width}b}' for value, width in fields)
    assert len(bits) % 8 == 0
    return int(bits, 2).to_bytes(len(bits)//8, 'big')


def invoke(fun, data, room, results):
    buf = C.create_string_buffer(data); dst = (C.c_ubyte * (room+8))(*([0xCD]*(room+8)))
    out = [U(SENTINEL) for _ in range(results)]
    ok = fun(buf, len(data), C.byref(dst, 4), room, *(C.byref(x) for x in out))
    assert bytes(dst[:4]) == bytes(dst[-4:]) == b'\xcd'*4
    if not ok:
        assert bytes(dst) == b'\xcd'*(room+8) and all(x.value == SENTINEL for x in out)
    return ok, bytes(dst[4:-4]), [x.value for x in out]


def check_headers(h):
    count = 0
    for ver,layer,ri,br,pad,mode in product((3,2,0),(1,2,3),range(3),range(15),range(2),range(4)):
        ext = (ri+br)%4; crc = (mode+pad)%2
        data = header(ver,layer,ri,br,mode,ext,pad,crc)
        ok, dst, (size,) = invoke(h,data,48,1)
        shift = {3:0,2:1,0:2}[ver]; lsf = int(ver != 3); rate = (44100,48000,32000)[ri] >> shift
        kbps = KBPS[lsf][layer-1][br]
        expected = (0 if not kbps else (kbps*12000//rate+pad)*4 if layer==1 else
                    kbps*144000//(rate*(2 if layer==3 and lsf else 1))+pad)
        assert ok and size == expected and struct.unpack('<12I',dst) == (
            layer,rate,kbps*1000,(384,1152,1152>>lsf)[layer-1],1 if mode==3 else 2,
            ri+3*shift,lsf,mode,ext,crc,{3:1,2:2,0:25}[ver],pad), (data.hex(),dst,size)
        count += 1
    bad = [header(ver=1),header(rate=3),header(bitrate=15),b'\x00'+header()[1:],b'\xff\xe1\x90\x00']
    for raw in bad + [header()[:n] for n in range(4)]: assert not invoke(h,raw,48,1)[0]
    assert not invoke(h,header(),47,1)[0]
    return {'accepted':count, 'refused':len(bad)+5}


def side_case(ver, ri, stereo, variant, crc, corrupt=None):
    # Golden region boundaries for long addresses (1,2), in Huffman pairs.
    # A short block region instead uses the fixed switching-point split.
    physical = ri+{3:0,2:3,0:6}[ver]
    long_regions = ((4,10),(4,10),(4,10),(6,15),(6,15),(6,15),(6,15),(6,15),(12,30))[physical]
    channels=2 if stereo else 1; granules=2 if ver==3 else 1
    back = 411 if ver==3 else 239
    fields=[(back,9 if ver==3 else 8),(0,(3 if stereo else 5) if ver==3 else channels)]
    if ver==3: fields += [(12-ch,4) for ch in range(channels)]
    records=[]
    for gr,ch in product(range(granules),range(channels)):
        i=gr*channels+ch; last=i==granules*channels-1
        part=87+i*9; big=45+i; gain=1+i; scale=(11 if ver==3 else 429)-i
        split=(variant+i)%4; short=int(split>0); block=split
        mixed=int((variant+gr)%2==0) if short else 0
        vals=(part,12),(289 if corrupt=='big' and last else big,9),(gain,8),(scale,4 if ver==3 else 9),(short,1)
        fields.extend(vals)
        if short:
            fields += [(0 if corrupt=='block' and last else block,2),(mixed,1),(24,5),(17,5),(1,3),(6,3),(3,3)]
            marks=(24,17,0,1,6,3)
            if block==2: end=36 if physical==8 else 18
            else: end=18 if physical<3 else 54 if physical==8 else 27
            cut=(end,288)
        else:
            fields += [(24,5),(17,5),(29,5),(1,4),(2,3)]
            marks=(24,17,29,0,0,0); cut=long_regions
        if ver==3: fields += [(i%2,1)]
        fields += [(1,1),(0,1)]
        scfsi=12-ch if gr else 0
        r0=min(big,cut[0]); r1=min(big,cut[1])-r0
        starts=((3,8 if physical<3 else 6) if mixed else (0,0)) if block==2 else (13,22)
        records.append(struct.pack('<HHhH12B3H2B4x',part,big,gain-2,scale,block,mixed,*marks,
                                   i%2 if ver==3 else 0,1,0,scfsi,r0,r1,big-r0-r1,*starts))
    packet=header(ver,3,ri,9,1 if stereo else 3,2,0,crc)+(b'\xd1\x82' if crc else b'')+pack_bits(fields)
    return packet,b''.join(records),back


def check_sides(s):
    count=0
    for ver,ri,stereo,variant,crc in product((3,2,0),range(3),range(2),range(4),range(2)):
        data,want,back = side_case(ver,ri,stereo,variant,crc)
        ok,got,results = invoke(s,data+b'extra',len(want),2)
        assert ok and got==want and results==[len(data),back], (ver,ri,stereo,variant,crc,got.hex(),want.hex())
        count+=1
    data,want,_=side_case(3,0,True,0,1)
    for n in range(len(data)): assert not invoke(s,data[:n],len(want),2)[0]
    assert not invoke(s,data,len(want)-1,2)[0]
    for kind in ('big','block'):
        bad,_,_=side_case(3,0,True,0,1,kind)
        assert not invoke(s,bad,len(want),2)[0]
    assert not invoke(s,header(layer=2)+data[4:],len(want),2)[0]
    return {'accepted':count,'refused':len(data)+4}


def main():
    a=argparse.ArgumentParser(description=__doc__); a.add_argument('--native',required=True,type=Path)
    a.add_argument('--out',required=True,type=Path); a.add_argument('--cc',default='cc'); args=a.parse_args()
    args.out.mkdir(parents=True,exist_ok=True); objects=[]
    for mod,proc in [('frame','mpa_header'),('side_info','mp3_side_info')]:
        generated=args.out/(mod+'.c'); objects.append(generated)
        with generated.open('wb') as f: subprocess.run([args.native.resolve(),'export',HERE/(mod+'.vive'),proc,'vive_'+proc],stdout=f,check=True)
    lib=args.out/'framing.so'
    subprocess.run([args.cc,'-O2','-fPIC','-shared','-I',ROOT/'core/runtime',*objects,'-o',lib],check=True)
    dll=C.CDLL(str(lib.resolve())); h=dll.vive_mpa_header;s=dll.vive_mp3_side_info
    for fn,count in ((h,1),(s,2)):
        fn.argtypes=[P,C.c_size_t,P,C.c_size_t]+[C.POINTER(U)]*count;fn.restype=C.c_bool
    result={'mpeg_headers':check_headers(h),'layer_iii_side_information':check_sides(s)}
    (args.out/'frame-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))

if __name__=='__main__': main()
