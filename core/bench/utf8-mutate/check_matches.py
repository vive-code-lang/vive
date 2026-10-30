"""Compare every selected match, its index, the sequence length and fused end."""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys

from check import HERE, MAX
from text_history import compare


def cases():
    rows = set()

    def put(text, hay, other, pattern, same=False):
        packed = sum(n << (16 * i) for i, n in enumerate((*hay, *pattern)))
        raw = text if same else text + other
        # Include both exhaustion probes, even when every scalar matches.
        length = len(text[hay[0]:hay[1]].decode(errors='replace'))
        for reverse, indexed, rank in product(range(2), range(2), range(length + 3)):
            mode = 8 + reverse + 2 * same + 4 * indexed + 16 * rank
            rows.add((len(text), packed, mode, MAX, raw))

    def words(n):
        return [bytes(p) for k in range(n+1) for p in product(b'ab', repeat=k)]

    for text, pattern in product(words(4), words(3)):
        put(text, (0, len(text)), pattern, (0, len(pattern)))
    for text, pattern in [
        ('ababa','aba'), ('aaaaa','aa'), ('aé中🙂é',''), ('',''), ('ééé','éé'),
        ('中🙂中🙂','中🙂'), ('x\0x\0','\0'), ('aππa','π'), ('a🙂é','🙂x'),
    ]:
        text, pattern = text.encode(), pattern.encode()
        put(b'!'+text+b'?', (1,1+len(text)), b'__'+pattern+b'.', (2,2+len(pattern)))
        for offset in range(len(text)+1):
            if offset == len(text) or text[offset] & 192 != 128:
                put(text, (0,len(text)), text, (offset,len(text)), True)
                put(text, (offset,len(text)), text, (offset,offset), True)
    # The first and second byte alignments of each short-pattern width are
    # distinct, including under a nonzero parent offset and in reverse.
    patterns=[bytes(range(65,65+width)) for width in range(3,10)]
    patterns.extend(x.encode() for x in ['éa','🙂','é中','é🙂','aé🙂','🙂🙂'])
    for pattern in patterns:
        for body in (pattern+b'!'+pattern, b'x'+pattern+b'?'+pattern+b'y',
                     b'q'+pattern[:-1]+b'Z'+pattern+b'q'):
            text=b'__'+body+b'_'
            put(text,(2,2+len(body)),b'!'+pattern+b'.',(1,1+len(pattern)))
    for text in [b'\x80', b'\xc2', 'aé中'.encode(), b'abc']:
        for lo,hi in product([0,1,2,len(text),len(text)+1], repeat=2):
            put(text, (lo,hi), text, (0,len(text)), True)
            put(b'z'+text, (1,len(text)+1), text, (lo,hi))
    return sorted(rows)


def qualify(issuer, out):
    q, frames = compare(issuer, out, 'matches', cases(), source_name='literal')
    word = lambda f,i: int.from_bytes(f[8*i:8*i+8], 'little')
    q.update(selected=sum(word(f,0)==0 for f in frames),
             empty_matches=sum(word(f,0)==0 and word(f,2)==0 for f in frames),
             exhausted=sum(word(f,0)==1 for f in frames),
             same_owner=sum(bool(word(f,6)&2) for f in frames))
    q['rejections'] = {}
    for name, message in [('matches-wrong-owner','different view'),
                          ('matches-reversed-roots','different ordered pair of views')]:
        src = HERE/(name+'.vive')
        routes = [('check', ['vive','check',src]),
                  ('reference',['nativeC','reference',src,'wrong']),
                  ('export',['nativeC','export',src,'wrong','vive_bad'])]
        for route, (exe,*args) in routes:
            run = subprocess.run([issuer/'.lake/build/bin'/exe,*args],
                                 capture_output=True,text=True)
            assert run.returncode==1 and message in run.stderr,(name,route,run.stderr)
            q['rejections'][name+'/'+route] = run.stderr.strip()
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q)


if __name__ == '__main__':
    qualify(*map(Path,sys.argv[1:]))
