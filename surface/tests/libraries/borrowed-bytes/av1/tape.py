"""Decode original literal expectations without consulting either compiler."""
import struct


def decode(data):
    def words(at,count):
        if at+count*4>len(data):raise ValueError('truncated header tape')
        return struct.unpack_from('<'+'I'*count,data,at)
    count,=words(0,1)
    if count>100_000:raise ValueError('header tape row budget exceeded')
    rows=[];at=4
    for _ in range(count):
        size,ok,span,payload,kind=words(at,5);at+=20
        if size>65536 or at+size>len(data):raise ValueError('truncated or oversized input body')
        if ok not in (0,1):raise ValueError('invalid acceptance bit')
        if ok and not (2<=span<=0x7fffffff and payload+2<=span and kind<16):
            raise ValueError('invalid declared success fields')
        body=data[at:at+size];at+=size
        rows.append(dict(bytes=list(body),ok=bool(ok),words=[span,payload,kind] if ok else []))
    if at!=len(data):raise ValueError('trailing header tape bytes')
    return rows


def summary(rows):
    return dict(cases=len(rows),unique_headers=len({bytes(r['bytes']) for r in rows}),
        accepted=sum(r['ok'] for r in rows),refused=sum(not r['ok'] for r in rows),
        accepted_span_beyond_input=sum(r['ok'] and r['words'][0]>len(r['bytes']) for r in rows))
