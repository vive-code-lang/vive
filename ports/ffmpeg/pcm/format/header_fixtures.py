"""Generate independent integer PCM payloads and expose the bytes fed to the native demuxer."""
import struct


def signal(bits,sign,big,floating,channels,frames=257):
    values=[(((i*17+c*29)%128)-64)*256 for i in range(frames) for c in range(channels)]
    width=(bits+7)//8*8
    if floating:
        fmt=('>' if big else '<')+('f' if width==32 else 'd')
        raw=b''.join(struct.pack(fmt,v/32768) for v in values)
    else:
        order='big' if big else 'little'
        raw=b''.join(((v >> 8 if width==8 else v<<(width-16))+(0 if sign else 1<<(width-1))).to_bytes(width//8,order,signed=sign) for v in values)
    return raw,struct.pack('<'+'h'*len(values),*values)


def codec(bits,sign,big,floating):
    width=(bits+7)//8*8
    return 'pcm_'+('f' if floating else 's' if sign else 'u')+str(width)+('' if width==8 else 'be' if big else 'le')


def avr(raw,bits,ch,rate,signs):
    name=b'Vive PCM'
    return b'2BIT'+name+struct.pack('>HHH',0 if ch==1 else 0xffff,bits,signs)+bytes(5)+rate.to_bytes(3,'big')+bytes(102)+raw
