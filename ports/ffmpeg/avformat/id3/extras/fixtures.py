"""ID3v2 extra frames for the stock/Surface differential."""
import struct
import zlib


def syncsafe(size):
    return bytes((size>>shift)&127 for shift in (21,14,7,0))


def frame(name, data, version=3):
    if version == 2:
        return name[:3].encode()+len(data).to_bytes(3,'big')+data
    size = syncsafe(len(data)) if version == 4 else len(data).to_bytes(4,'big')
    return name.encode()+size+b'\0\0'+data


def tag(version, frames):
    body = b''.join(frames)
    return b'ID3'+bytes((version,0,0))+syncsafe(len(body))+body


def image():
    def chunk(kind, data):
        return struct.pack('>I',len(data))+kind+data+struct.pack('>I',zlib.crc32(kind+data))
    return (b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',1,1,8,2,0,0,0))+
            chunk(b'IDAT',zlib.compress(b'\0\x31\x64\x92'))+chunk(b'IEND',b''))


def chap(element, start, end, subframes):
    return element+b'\0'+struct.pack('>IIII',start,end,0xffffffff,0xffffffff)+b''.join(subframes)


def bodies():
    png = image()
    return [('GEOB',b'\x03application/test\0name.ext\0description\0A\x00B'),
            ('APIC',b'\x03IMAGE/JPEG\0\x03cover   \0'+png),
            ('CHAP',chap(b'first',42,1042,[frame('TIT2',b'\x03chapter title'),
                                           frame('TPE1',b'\x03chapter artist'),
                                           frame('JUNK',b'ignored')])),
            ('PRIV',b'owner\0'+bytes(range(256)))]


def embedded(version):
    records = bodies()
    if version == 2:
        return tag(2,[frame('GEO',records[0][1],2),
                      frame('PIC',b'\x03jPg\x03poster   \0'+image(),2),
                      frame('TT2',b'\x03file title',2)])
    records += [('PRIV',b'OWNER\0second'),('APIC',b'\x00image/png\0\x04\0'+image()),
                ('CHAP',chap(b'invalid',900,2,[])),('CHAP',chap(b'last',1042,2000,[])),
                ('TIT2',b'\x03file title')]
    return tag(version,[frame(n,d,version) for n,d in records])


def cases():
    def row(label,name,data,*,wide=1,declared=None,mode=0,chunk=17,seek=1,read_limit=0,
            publish_limit=0,flags=0):
        params=(mode,int.from_bytes(name.encode().ljust(4,b'\0'),'big'),wide,
                (len(data) if declared is None else declared)&0xffffffff,
                len(data),chunk,seek,read_limit,publish_limit,flags)
        return label,struct.pack('>10I',*params)+data
    for name,data in bodies():
        for size in range(len(data)+1):
            for declared in (size,len(data)):
                yield row(f'{name} trunc {size}/{declared}',name,data[:size],declared=declared,
                          chunk=1+size%9,seek=size%2,flags=4*(size%3==0))
        for extra in (-7,0,1,10,77):
            yield row(f'{name} declared {extra}',name,data,declared=extra)
        yield row(name+' suffixed tag',name,data,flags=2)
        for cap in (1,30,55,64,96,128,256,512,1024,1536,2048,4096):
            yield row(f'{name} read cap {cap}',name,data,read_limit=cap)
            yield row(f'{name} consumer cap {cap}',name,data,publish_limit=cap,flags=1)
    for enc in range(256):
        tail=b'\x00A\x00\x00' if enc in (1,2) else b'name\0'
        yield row(f'GEOB encoding {enc}','GEOB',bytes((enc,))+b'x\0'+tail+tail+b'\xffg')
        yield row(f'APIC type {enc}','APIC',b'\x03image/gif\0'+bytes((enc,))+b'   \0G')
    for prefix in (b'',b'image/',b'Image/',b'ImagE/'):
        for mime in (b'GiF',b'JPeG',b'JpG',b'PnG',b'TiFf',b'bMP',b'WeBp',b'bad',b'\x0fjpg',b'A'*64):
            yield row('APIC MIME '+repr(prefix+mime),'APIC',b'\x00'+prefix+mime+b'\0\x12middle  spaces   \0a')
    for mime in (b'JPG',b'jpg',b'PNG',b'GIF',b'???',b'P',b''):
        yield row('PIC v2.2 '+repr(mime),'PIC',b'\x00'+mime+b'\x03name \0ABC',wide=0)
    for label in ('CHA0','PRI1','GEO0','PIC0','APIC','CHAx','foo!',''):
        yield row('legacy lookup '+label,label,b'\0'+bytes(24),wide=0)
    for encoding,txt in [(1,b'\xfe\xff\x00A\x00\x00'),(1,b'\xff\xfeA\x00\x00\x00'),
                         (1,b'\x12\x34OO'),(2,b'\x00\xd8\x00a\x00\x00'),(3,'世界  '.encode()+b'\0')]:
        yield row(f'encoded picture {encoding}/{txt!r}','APIC',bytes([encoding])+b'image/jpg\0\x10'+txt+b'jpg')
    for n in (0,1,9,10,11,255,0x80000000,0xffffffff):
        nested=b'TIT2'+struct.pack('>I',n)+b'\0\0\x03A'
        yield row('chapter nested length '+str(n),'CHAP',chap(b'ch',1,3,[nested]))
    for n in (0,1,63,2000,8000):
        text=b'A'*n
        for limit in (1,63,300,1024,1600,4000,9000):
            yield row('PRIV key limit '+str((n,limit)),'PRIV',text+b'\0long\x00tail',publish_limit=limit)
            yield row('PRIV value limit '+str((n,limit)),'PRIV',b'owner\0'+bytes(range(256))*(n//256+1),
                      publish_limit=limit)
            yield row('CHAP copy limit '+str((n,limit)),'CHAP',
                      chap(b'chapter',2,4,[frame('TPE1',b'\x03'+text)]),publish_limit=limit)
            yield row('record payload allocation '+str((n,limit)),'GEOB',b'\x00x\0n\0d\0'+text,read_limit=limit)
    for version in (2,3,4):
        data=embedded(version)
        for mode in (1,2):
            for chunk in (1,8,33,1000):
                for seek in (0,1):
                    yield row(f'ID3v2.{version} grouped {mode}/{chunk}/{seek}','',data+b'AUDIO',mode=mode,
                              chunk=chunk,seek=seek,flags=1)
            for offset in (0,1,5,10,len(data)//2,len(data)-1):
                yield row(f'ID3v2.{version} physical cut {mode}/{offset}','',data[:offset],mode=mode)
