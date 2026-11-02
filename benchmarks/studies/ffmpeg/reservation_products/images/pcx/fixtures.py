"""Generate the historical PCX rows, pixel planes and palette at the requested dimensions."""
import struct
import sys

def rle(src,limit=63):
    out=bytearray();i=0
    while i<len(src):
        j=i+1
        while j<min(i+limit,len(src)) and src[j]==src[i]: j+=1
        if j-i>1 or src[i]>=192: out.append(192|(j-i))
        out.append(src[i])
        i=j
    return bytes(out)
def palette(n):
    return bytes(b for i in range(n) for b in ((3*i+1)&255,(5*i+2)&255,(7*i+3)&255))
def native(colors):
    return b''.join(int((255<<24)|int.from_bytes(rgb,'big')).to_bytes(4,sys.byteorder) for rgb in
                    [colors[n:n+3] for n in range(0,len(colors),3)])
def make(data, name,bits,planes,width,height,compressed=1,padding=0,origin=(2,7),mutations=()):
    pitch=((width*bits+7)//8+padding); pixel=bytearray(); rows=[]
    colors=palette(256 if bits==8 and planes==1 else 16)
    hdr=bytearray(128)
    struct.pack_into('<BBBBHHHHHH',hdr,0,10,5,compressed,bits,*origin,origin[0]+width-1,origin[1]+height-1,3,2)
    hdr[16:64]=palette(16);hdr[65]=planes;struct.pack_into('<H',hdr,66,pitch)
    for y in range(height):
        samples=[bytearray(pitch) for _ in range(planes)]
        for x in range(width):
            if bits==8:
                vals=[(202+p*7 if x%157<65 else x*7+p*13+19*y)&255 for p in range(planes)]
                for p,v in enumerate(vals): samples[p][x]=v
                pixel.extend(vals)
            elif planes==1:
                value=(x*11+3*y)&((1<<bits)-1)
                pos=x*bits
                samples[0][pos>>3] |= value<<(8-bits-(pos&7));pixel.append(value)
            else:
                value=(x+3*y)&((1<<planes)-1)
                for p in range(planes): samples[p][x>>3] |= ((value>>p)&1)<<(7-(x&7))
                pixel.append(value)
        for p,s in enumerate(samples): s[(width*bits+7)//8:]=bytes([177+p])*padding
        row=b''.join(samples)
        rows.append(rle(row) if compressed else row)
    body=bytes(hdr)+b''.join(rows)
    if bits==8 and planes==1: body+=b'\x0c'+colors
    if not (bits==8 and planes==3):
        if bits*planes==1: nc=b'\x00\x00\x00'+b'\xff\xff\xff'
        else: nc=colors
        pal=native(nc).ljust(1024,b'\0')
    else: pal=b''
    path=data/(name+'.pcx');path.write_bytes(body)
    (data/(name+'.pixels')).write_bytes(pixel+pal)
    return path, data/(name+'.pixels')
