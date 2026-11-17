"""Compare complete state, real cursor, live table identity, and reentrant log events."""
import argparse
from collections import Counter
import itertools
import json
from pathlib import Path
import struct
import shlex
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client
from upstream.stream_output import run_output
import tempfile

WORDS=168


def bits(value,width):return f'{value:0{width}b}'


def case(aot,rate,short,seq,shape,bands,group,predict,prediction,*,fixed=0,start=0,
         previous=0,prior=0,oldseq=0,reserved=0,strict=0,mutation=0,logical=None):
    if aot==39:
        window=oldseq
        prefix=''
    else:
        window=seq
        prefix=bits(reserved,1)+bits(seq,2)+bits(shape,1)
    payload=(bits(bands&15,4)+bits(group,7)) if window==2 else (bits(bands,6)+(bits(predict,1) if aot!=39 else '')+prediction)
    s='0110101'[:start]+prefix+payload+'01001101110100010110110101001011101100100110101101'
    limit=len(s) if logical is None else logical
    s+='0'*(-len(s)%8);raw=int(s,2).to_bytes(len(s)//8,'big').hex()
    return ' '.join(map(str,(aot,rate,short,oldseq,previous,prior,strict,fixed,start,limit,mutation,raw)))


def vectors():
    for group,short in itertools.product(range(128),range(2)):
        q=case(2,group%13,short,2,group&1,4,group,0,'',start=group&7,previous=[-3,0,1,8][group&3])
        yield 'grouping',q,group
    for aot,rate,short in itertools.product((1,2,4,17,23,39),range(13),range(2)):
        for seq in range(4):
            for high in (False,True):
                q=case(aot,rate,short,seq,rate&1,63 if high else 5,0x49,0,'',fixed=rate&1,
                       start=(rate+seq)&7,oldseq=seq,previous=(rate%10)-2,prior=0)
                yield 'rate/sequence/limit',q,None
    for aot,reset,flag,fixed in itertools.product((1,2,4,17,23,39),range(4),range(2),range(2)):
        suffix=(bits(flag,1)+bits((0,1,30,31)[reset],5)+'1100110101011100' if aot==1 else
                bits(flag,1)+bits(1700,11)+bits(reset,3)+'101101100111')
        yield 'Main, LC, LTP or ELD prediction',case(aot,4,reset&1,0,1,6,0,1,suffix,
                fixed=fixed,prior=1,previous=8,start=reset),None
    for aot,strict,mode,seq in itertools.product((1,2,4,23,39),range(2),range(4),range(4)):
        yield 'synchronous log',case(aot,5,0,seq,1,63,0x69,1,'1111111111110010111',
                           oldseq=0,reserved=1,strict=strict,mutation=mode,previous=-3),None
    for aot,seq,start in itertools.product((1,2,4,23,39),range(4),range(8)):
        for n in (0,1,3,7,11,17,29):
            yield 'logical limit and padding',case(aot,4,1,seq,1,6,0x56,1,'10101111111110010100',
                                     oldseq=seq,prior=1,start=start,logical=start+n),None


def snapshot(app,rows):
    raw=('\n'.join(q for _,q,_ in rows)+'\n').encode()
    with tempfile.TemporaryFile() as diagnostics:
        observed = run_output([app], raw, stderr=diagnostics)
        diagnostics.seek(0)
        messages = diagnostics.read()
    if b"Sanitizer" in messages or b"runtime error:" in messages:
        raise ValueError((app, messages[-600:]))
    pos=0
    for label,q,formal in rows:
        h=struct.unpack_from('<7I',observed,pos);pos+=28
        state=struct.unpack_from('<168I',observed,pos);pos+=168*4
        logs=[]
        for _ in range(h[2]):
            logs.append(struct.unpack_from('<171I',observed,pos));pos+=171*4
        yield h,state,logs
    assert pos==len(observed),(app,pos,len(observed))


def grade(stock,checked):
    rows=list(vectors());count=Counter();codes=Counter();tables=Counter();diagnostics=Counter();mutations=Counter()
    for (label,q,group),(h,s,logs),(v,t,vl) in zip(rows,snapshot(stock,rows),snapshot(checked,rows),strict=True):
        assert h==v and s==t and logs==vl,(q,h,v,[(i,a,b) for i,(a,b) in enumerate(zip(s,t)) if a!=b][:12],logs[:1],vl[:1])
        count[label]+=1;codes[str(struct.unpack('i',struct.pack('I',h[0]))[0])]+=1
        if h[0]==0:tables[str(s[16])]+=1
        for log in logs:
            diagnostics[str(log[0])]+=1
            if q.split()[10]!='0':mutations[q.split()[10]+'/'+str(log[0])]+=1
        if group is not None:
            groups=[1]
            for bit in bits(group,7):
                if bit=='1':groups[-1]+=1
                else:groups.append(1)
            assert h[0]==0 and list(s[18:18+len(groups)])==groups and s[5]==len(groups) and s[7]==8 and s[0]==4
            assert s[18+len(groups):26]==(0x51,)*(8-len(groups))
    assert set(diagnostics)==set('123456') and len(tables)>=6 and len(codes)>=4
    return {'cases':len(rows),'families':dict(count),'return_codes':dict(codes),'original_table_masks':dict(tables),
            'synchronous_diagnostics':dict(diagnostics),'mutating_callbacks':dict(mutations)}



if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    programs = []
    for name, product in (("stock", args.stock), ("vive", args.vive)):
        configuration = next(line.split('"')[1] for line in (product / "config.h").read_text().splitlines()
                             if line.startswith("#define FFMPEG_CONFIGURATION "))
        flags = [flag for option in shlex.split(configuration) if option.startswith("--extra-cflags=")
                 for flag in shlex.split(option.partition("=")[2])]
        programs.append(compile_client(product, HERE / "client.c", args.out / name, flags=("-std=c17", *flags)))
    result = grade(*programs)
    (args.out / "observations.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["cases"], "AAC channel headers matched all states, window groups, diagnostics and bit positions")
