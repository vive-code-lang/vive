"""Independent Sphere headers, codec payloads and original speech recordings."""
from pathlib import Path
import struct

def signal(bits, big, channels, frames):
    values = [(((i * 17 + ch * 29) % 128) - 64) * 256 for i in range(frames) for ch in range(channels)]
    byteorder = "big" if big else "little"
    encoded = b"".join((v >> 8 if bits == 8 else v << (bits - 16)).to_bytes(bits // 8, byteorder, signed=True)
                       for v in values)
    return encoded, struct.pack("<" + "h" * len(values), *values)


def sphere(lines, audio, size=1024, eol=b'\n', tag=b'NIST_1A', size_text=None):
    size_line = f'{size:7}'.encode() if size_text is None else size_text
    header = tag+b'\n'+eol.join([size_line, *(line.encode() if isinstance(line,str) else line for line in lines)])+eol
    return header.ljust(size, b' ') + audio


def fields(bits=16, channels=1, hz=8000, big=False, count=1025):
    return [f'channel_count -i {channels}', f'sample_rate -i {hz}', f'sample_n_bytes -i {(bits+7)//8}',
            f'sample_count -i {count}', f'sample_byte_format -s2 {"10" if big else "01"}']


def g711(data, alaw=False):
    samples = []
    for byte in data:
        if alaw:
            value = byte ^ 0x55; segment = (value >> 4) & 7
            level = (value & 15) << 4
            level = level+8 if segment==0 else (level+0x108) << (segment-1)
            samples.append(level if value & 128 else -level)
        else:
            value = byte ^ 0xff
            level = (((value & 15) << 3) + 132) << ((value >> 4) & 7)
            samples.append(132-level if value & 128 else level-132)
    return struct.pack('<'+'h'*len(samples), *samples)


def inputs(out, samples):
    out.mkdir(parents=True,exist_ok=True)
    rows={}
    def add(name, wire, codec=None, decoded=None):
        p=out/(name+'.sph');p.write_bytes(wire);rows[name]=(p,codec,decoded)
    for bits in (8,16,24,32,64):
        for big in (False,True):
            channels=2 if big else 1; raw,decoded=signal(bits,big,channels,1025)
            kind='pcm_s'+str(bits)+('' if bits==8 else 'be' if big else 'le')
            add(f'pcm-{bits}-{int(big)}',sphere(fields(bits,channels,big=big)+['end_head'],raw),kind,decoded)
    audio,pcm=signal(16,False,1,1025);raw=bytes((i*67+i//3)&255 for i in range(1025))
    laws=[('ulaw',['sample_coding -s4 ULaw'],False),('mu-law',['sample_coding -s6 mu-LAw'],False),
          ('alaw',['sample_coding -s4 aLaW'],True),('format-mulaw',['sample_byte_format -s6 MU-laW'],False),
          ('override-pcm',['sample_byte_format -s6 mu-law','sample_coding -s3 pcm'],False),
          ('unknown-with-mulaw',['sample_byte_format -s6 mu-law','sample_coding -s3 xyz'],False)]
    for name,extra,a in laws:
        add(name,sphere(fields(8)+extra+['end_head'],raw),'pcm_alaw' if a else 'pcm_mulaw',g711(raw,a))
    for name,extra in [ ('metadata',['recipient -s5 first','Recipient -s6 second','_name -s4 A B C','badmetadata',
                                      'K'*31+' -s2 value31','L'*32+' -s2 value32','M'*60+' -s2 value60',
                                      'wide -s255 '+'Q'*260,'after -s5 alive']),
                        ('repeated',['channel_count -i 1','channel_count -i','sample_n_bytes -i 2',
                                     'sample_n_bytes -i TWENTY','sample_rate -i +8000suffix','sample_count -i +1025more',
                                     'sample_sig_bits -i 16','sample_sig_bits -i','sample_coding -s5 PCM',
                                     'sample_coding -s0','sample_byte_format -s1 1','sample_byte_format -s0']),
                        ('key-prefix',['channel_count_suffix -i 1','sample_rate_plus -i 8000','sample_sig_bits_more -i 16',
                                       'end_header_prefix','does_not_apply -s5 later']),
                        ('leading-space',[' channel_count -i 9',' sample_rate -i 123','sender -s5 first']),
                        ('decimal-wrap',['channel_count -i 4294967297','sample_rate -i 4294975296',
                                         'sample_n_bytes -i 4294967298','sample_sig_bits -i 4294967312']),
                        ('negative-unsigned',['channel_count -i -4294967295']),
                        ('negative-u64-limit',['channel_count -i -18446744073709551615']),
                        ('sig-bits',['sample_n_bytes -i 3','sample_sig_bits -i 16'])]:
        add(name,sphere(fields()+extra+['end_head'],audio),'pcm_s16le',pcm)
    for name,eol in [('cr',b'\r'),('crlf',b'\r\n'),('nul-lines',b'\0')]:
        add(name,sphere(fields()+['end_head'],audio,eol=eol),'pcm_s16le',pcm)
    add('padded-4096',sphere(fields()+['end_head'],audio,size=4096),'pcm_s16le',pcm)
    add('size-decimal-prefix',sphere(fields()+['end_head'],audio,size_text=b'  +1024text'),'pcm_s16le',pcm)
    add('size-long-wrap',sphere(fields()+['end_head'],audio,size_text=b'4294968320'),'pcm_s16le',pcm)
    add('duration-long-saturated',sphere(fields()+['sample_count -i 999999999999999999999999','end_head'],audio),'pcm_s16le',pcm)
    add('duration-negative',sphere(fields()+['sample_count -i -1','end_head'],audio),'pcm_s16le',pcm)
    stereo,decoded=signal(16,False,2,1025)
    add('negative-u64-two-channels',sphere(fields(channels=2)+['channel_count -i -18446744073709551614','end_head'],stereo),
        'pcm_s16le',decoded)
    add('unknown-codec',sphere(fields()+['sample_coding -s6 future','end_head'],audio))
    faults={'channel-zero':['channel_count -i 0'],'channel-high':['channel_count -i 32768'],
            'negative-u64-overflow':['channel_count -i -18446744073709551616'],
            'negative-u64-overflow-next':['channel_count -i -18446744073709551617'],
            'positive-u64-overflow':['channel_count -i 18446744073709551616'],
            'negative-byte-width':['sample_n_bytes -i -1'],'byte-width-4096':['sample_n_bytes -i 4096'],
            'sig-zero':['sample_sig_bits -i 0'],'sig-high':['sample_sig_bits -i 32768'],
            'byte-format-unknown':['sample_byte_format -s2 zz'],'invalid-header-no-end':[]}
    for name,extra in faults.items():
        tail=[] if name=='invalid-header-no-end' else ['end_head'];add(name,sphere(fields()+extra+tail,audio))
    add('size-zero',sphere(fields()+['end_head'],audio,size_text=b'+0'))
    add('size-invalid',sphere(fields()+['end_head'],audio,size_text=b'garbled'))
    add('eof-before-end',b'NIST_1A\n   4096\nchannel_count -i 1\n')
    prefix=b'NIST_1A\n'; body=b'sample_rate -i 8000\nend_head\n'; width=len(prefix)+8+len(body)
    add('end-exact',prefix+f'{width:7}\n'.encode()+body+audio)
    add('end-one-more',prefix+f'{width+1:7}\n'.encode()+body+b' '+audio)
    add('padding-truncated',sphere(fields()+['end_head'],b'')[:200])
    add('wrong-magic',sphere(fields()+['end_head'],audio,tag=b'NOTSPHR'))
    sample=samples/'nistsphere/nist-ulaw.nist'
    rows['original-mulaw']=(sample,'pcm_mulaw',g711(sample.read_bytes()[1024:]))
    shn=(samples/'lossless-audio/luckynight-partial.shn').read_bytes()
    add('wrapped-original-shorten',sphere(fields(16,2,44100,count=0)+['sample_coding -s20 PcM,EmBeDdEd-ShOrTeN-v2','end_head'],shn),'shorten')
    return rows
