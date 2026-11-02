"""Generate the ten independent R56 FITS image and raster fixtures."""
import struct

FORMATS = {8:"B",16:"h",32:"i",64:"q",-32:"f",-64:"d"}

def independent_header(w,h,c,b,first):
    cards = ['SIMPLE  =                    T' if first else "XTENSION= 'IMAGE   '"]
    def number(key,value):
        cards.append(f'{key:8}= {value}')
    number('BITPIX',b*8)
    number('NAXIS',2 if c==1 else 3)
    number('NAXIS1',w)
    number('NAXIS2',h)
    if c!=1:
        number('NAXIS3',c)
    if not first:
        number('PCOUNT',0)
        number('GCOUNT',1)
    number('DATAMIN',0)
    number('DATAMAX',2**(8*b)-1)
    if b==2:
        number('BZERO',32768)
    if c!=1:
        cards.append("CTYPE3  = 'RGB     '")
    cards.append('END')
    return ''.join(x.ljust(80) for x in cards).ljust(2880).encode('ascii')

def fixture(w,h,c,b,frame):
    planes = []
    for p in range(c):
        rows = []
        for y in range(h):
            vals = ((frame*23861 + p*19423 + y*997 + x*5953) % (1<<(8*b)) for x in range(w))
            rows.append(b''.join(v.to_bytes(b,'big') for v in vals))
        planes.append(rows)
    raw = b''.join(row for rows in planes for row in rows)
    plane_order = (0,) if c==1 else (2,0,1,3)[:c]
    wire = bytearray(b''.join(row for p in plane_order for row in reversed(planes[p])))
    if b==2:
        wire[::2] = bytes(v^0x80 for v in wire[::2])
    return raw,bytes(wire).ljust((len(wire)+2879)//2880*2880,b'\0')

def cards(rows):
    text=''.join((k if v is None else f'{k:8}= {v}').ljust(80) for k,v in rows)
    return text.ljust((len(text)+2879)//2880*2880).encode('ascii')

def unit(bits,w,h,planes,values,attrs,first=True,extra=()):
    prefix=('SIMPLE','                   T') if first else ('XTENSION',"'IMAGE   '")
    rows=[prefix,('BITPIX',bits),('NAXIS',2 if planes==1 else 3),('NAXIS1',w),('NAXIS2',h)]
    if planes!=1:
        rows.extend([('NAXIS3',planes),('CTYPE3',"'RGB     '")])
    if not first:
        rows.extend([('PCOUNT',0),('GCOUNT',1)])
    rows.extend(attrs.items());rows.extend(extra);rows.append(('END',None))
    word=FORMATS[bits]
    packed=b''.join(struct.pack('>'+word,v) for v in values)
    return cards(rows)+packed.ljust((len(packed)+2879)//2880*2880,b'\0'),packed

def write(directory):
    directory.mkdir(exist_ok=True)
    for width, height in ((31, 17), (320, 180)):
        for fmt, planes, size in (("gray", 1, 1), ("gbrap16be", 4, 2)):
            raw, wire = fixture(width, height, planes, size, 3)
            (directory / f"{width}-{fmt}.raw").write_bytes(raw)
            header = independent_header(width, height, planes, size, True)
            (directory / f"{width}-{fmt}.fits").write_bytes(header + wire)
        values = [((i * 6361) % 32767 - 16383) * 0.125 for i in range(width * height)]
        image, _ = unit(-32, width, height, 1, values, {"BLANK":999})
        (directory / f"{width}-float.fits").write_bytes(image)
