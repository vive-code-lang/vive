"""Compare every segment rank and the fused end against Rust's literal splitters."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys

from check import HERE, MAX
from text_history import compare


def cases():
    rows=set()

    def put(text, hay, other, pattern, same=False):
        packed=sum(n << (16*i) for i,n in enumerate((*hay,*pattern)))
        raw=text if same else text+other
        size=len(text[hay[0]:hay[1]].decode(errors='replace'))
        for method in range(7):
            limits=(0,1,2,3,255) if method in (2,3) else (0,)
            for limit,rank in product(limits,range(size+4)):
                mode=(1<<63) | (rank<<13) | (limit<<5) | (method<<2) | (same<<1)
                rows.add((len(text),packed,mode,MAX,raw))

    def words(length):
        return [bytes(word) for n in range(length+1) for word in product(b'ab',repeat=n)]

    for text,needle in product(words(4),words(2)):
        put(text,(0,len(text)),needle,(0,len(needle)))
    for text,needle in [('ababa','aba'),('aaaaa','aa'),('aé中🙂é',''),('',''),('🙂🙂🙂','🙂🙂'),
                        ('éaé','é'),('中🙂中🙂','中🙂'),('x\0x\0','\0'),('a🙂é','🙂x')]:
        text,needle=text.encode(),needle.encode()
        put(b'!'+text+b'?',(1,len(text)+1),b'__'+needle+b'.',(2,len(needle)+2))
        for i in range(len(text)+1):
            if i==len(text) or text[i]&192!=128:
                put(text,(0,len(text)),text,(i,len(text)),True)
                put(text,(i,len(text)),text,(i,i),True)
    # The first and second byte alignments of each short-pattern width are
    # distinct, including under a nonzero parent offset and in reverse.
    patterns=[bytes(range(65,65+width)) for width in range(3,10)]
    patterns.extend(x.encode() for x in ['éa','🙂','é中','é🙂','aé🙂','🙂🙂'])
    for pattern in patterns:
        for body in (pattern+b'!'+pattern, b'x'+pattern+b'?'+pattern+b'y',
                     b'q'+pattern[:-1]+b'Z'+pattern+b'q'):
            text=b'__'+body+b'_'
            put(text,(2,2+len(body)),b'!'+pattern+b'.',(1,1+len(pattern)))
    for text in [b'\x80',b'\xc2','aé中'.encode(),b'abc']:
        for lo,hi in product([0,1,2,len(text),len(text)+1],repeat=2):
            put(text,(lo,hi),text,(0,len(text)),True)
            put(b'z'+text,(1,len(text)+1),text,(lo,hi))
    return sorted(rows)


def qualify(issuer,out):
    q, frames=compare(issuer,out,'split_iter',cases(),source_name='literal')
    word=lambda f,i:int.from_bytes(f[8*i:8*i+8],'little')
    q.update(selected=sum(word(f,0)==0 for f in frames),
             selected_empty=sum(word(f,0)==0 and word(f,5)==0 for f in frames),
             exhausted=sum(word(f,0)==1 for f in frames),
             same_owner=sum(bool(word(f,6)&2) for f in frames),
             by_method={str(i):sum(word(f,1)==i for f in frames) for i in range(7)})
    q['wrong_owner']={}
    bad=HERE/'split-iter-wrong-owner.vive';bins=issuer/'.lake/build/bin'
    for route,argv in [('check',[bins/'vive','check',bad]),
                       ('reference',[bins/'nativeC','reference',bad,'wrong']),
                       ('export',[bins/'nativeC','export',bad,'wrong','vive_bad'])]:
        run=subprocess.run(argv,capture_output=True,text=True)
        assert run.returncode==1 and 'different view' in run.stderr,(route,run.stderr)
        q['wrong_owner'][route]=run.stderr.strip()
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q)


if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
