"""Independent AVR headers and PCM payloads."""
import struct
from pcm.format.header_fixtures import signal, codec, avr


def score(prefix):
    buf=prefix.ljust(16,b'\0')
    if buf[:4]!=b'2BIT':return 0
    ch,depth=struct.unpack_from('>HH',buf,12)
    return 25 if not ch or ch>256 or depth>256 else 50


def inputs(out):
    rows={}
    def add(name,body,c=None,decoded=None):
        path=out/(name+'.avr');path.write_bytes(body);rows[name]=(path,c,decoded)
    for bits,mask in [(8,0),(8,1),(16,1),(16,2),(24,2),(24,4),(32,0),(32,8),(64,128)]:
        sign=bool(mask&(1<<((bits+7)//8-1)));raw,decoded=signal(bits,sign,True,False,2,4113)
        add(f'native-{bits}-{mask}',avr(raw,bits,2,16000,mask),codec(bits,sign,True,False),decoded)
    raw,decoded=signal(16,True,True,False,1,4113);base=avr(raw,16,1,123456,65535)
    reserved=bytearray(base);reserved[18:23]=b'\xfa\x00\xb5\x07\xe1';reserved[26:128]=bytes((i*13+7)&255 for i in range(102))
    add('reserved-fields',reserved,'pcm_s16be',decoded)
    top=bytearray(base);top[23:26]=(0xffffff).to_bytes(3,'big');add('maximum-rate',top,'pcm_s16be',decoded)
    odd,p=signal(9,True,True,False,2,4113);add('odd-nine',avr(odd,9,2,16000,2),'pcm_s16be',p)
    for ch in [1,256,257,65534]:
        wire=bytearray(base);struct.pack_into('>H',wire,12,ch);add('channel-'+str(ch),wire)
    for bits,mask,name in [(0,0,'zero-depth'),(40,65535,'width40'),(64,0,'unsigned64'),(257,65535,'probe-width-257')]:
        wire=bytearray(base);struct.pack_into('>HH',wire,14,bits,mask);add(name,wire)
    zero=bytearray(base);zero[23:26]=bytes(3);add('rate-zero',zero)
    for cut in (4,12,13,14,16,18,23,24,25,26,127,128,129):add('cut-'+str(cut),base[:cut])
    add('wrong-magic',b'XBIT'+base[4:])
    return rows
