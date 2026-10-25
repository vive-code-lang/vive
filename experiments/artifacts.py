"""ELF64 attribution for Linux experiments; no mutation or custom binary packing."""
import hashlib
import struct
from pathlib import Path


def inspect_elf(filename):
    path = Path(filename); raw = path.read_bytes()
    if raw[:6] != b'\x7fELF\x02\x01':
        raise ValueError('Attribution currently supports little-endian ELF64 only')
    header = struct.unpack_from('<16sHHIQQQIHHHHHH', raw)
    phoff, shoff, ehsize, phsize, phnum, shsize, shnum, names_index = header[5], header[6], header[8], header[9], header[10], header[11], header[12], header[13]
    sections = [struct.unpack_from('<IIQQQQIIQQ', raw, shoff + i*shsize) for i in range(shnum)]
    names_header = sections[names_index]; names = raw[names_header[4]:names_header[4]+names_header[5]]
    def string(table, offset):
        return table[offset:table.find(b'\0', offset)].decode(errors='replace')
    ranges = [(0, ehsize), (phoff, phoff + phsize*phnum), (shoff, shoff + shsize*shnum)]
    rows, exports, needed = [], [], []
    for section in sections[1:]:
        name, kind, flags, address, offset, length, link, _, alignment, entry_size = section
        file_length = length if kind != 8 else 0
        if file_length: ranges.append((offset, offset+file_length))
        rows.append(dict(name=string(names,name),bytes=file_length,memory_bytes=length,flags=flags,address=address,offset=offset))
        if kind == 11:
            strings = sections[link]; table = raw[strings[4]:strings[4]+strings[5]]
            for at in range(offset,offset+length,entry_size):
                symbol_name, info, other, index, value, size = struct.unpack_from('<IBBHQQ',raw,at)
                if symbol_name and index and (info >> 4) in (1,2): exports.append(string(table,symbol_name))
        if kind == 6:
            strings = sections[link]; table = raw[strings[4]:strings[4]+strings[5]]
            for at in range(offset,offset+length,16):
                tag,value=struct.unpack_from('<qQ',raw,at)
                if tag==1:needed.append(string(table,value))
    segments=[]
    for i in range(phnum):
        kind,flags,offset,address,physical,filesize,memsize,alignment=struct.unpack_from('<IIQQQQQQ',raw,phoff+i*phsize)
        segments.append(dict(kind=kind,flags=flags,file_offset=offset,address=address,file_bytes=filesize,memory_bytes=memsize,alignment=alignment))
    merged=[]
    for start,end in sorted(ranges):
        if end>len(raw):raise ValueError('ELF section exceeds file')
        if merged and start<=merged[-1][1]:merged[-1][1]=max(merged[-1][1],end)
        else:merged.append([start,end])
    used=sum(end-start for start,end in merged)
    return dict(file_bytes=len(raw),executable_section_bytes=sum(s['bytes'] for s in rows if s['flags']&4),
                file_padding_bytes=len(raw)-used,elf_and_section_table_bytes=ehsize+phsize*phnum+shsize*shnum,
                sections=rows,exports=sorted(exports),needed=needed,segments=segments,
                writable_executable_load=any(p['kind']==1 and p['flags']&3==3 for p in segments),
                executable_stack=any(p['kind']==0x6474e551 and p['flags']&1 for p in segments),
                relro=any(p['kind']==0x6474e552 for p in segments),sha256=hashlib.sha256(raw).hexdigest())
