"""Exercise literal forward/reverse search and the two borrowed split results."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys

from check import HERE, MAX
from text_history import compare


def cases():
    rows=set()
    def put(text,hay,other,needle,same=False):
        code=sum(n<<(16*i) for i,n in enumerate((*hay,*needle)))
        for side in (0,1):
            rows.add((len(text),code,4+2*same+side,MAX,text if same else text+other))
    def strings(limit):
        return [bytes(word) for n in range(limit+1) for word in product(b'ab',repeat=n)]
    for text,needle in product(strings(6),strings(4)):
        put(text,(0,len(text)),needle,(0,len(needle)))
    needles=[b'',b'1',b'aaaaab',b'abab',b'abcabcabd',b'aaaaa',b'abaaba',b'abcabc',
             'é'.encode(),'🙂a'.encode(),'中π中'.encode(),b'\0a',b'01234567'*16+b'!']
    for i,j in product(range(8),repeat=2):
        for needle in needles:
            pattern=b'_'*j+needle+b'.'
            for mid in (needle+b'##'+needle,b'#'+needle+b'#',b'ba'*11+b'!',needle[:-1]+b'?'):
                text=b'.'*i+mid+b'#'
                put(text,(i,i+len(mid)),pattern,(j,j+len(needle)))
    # Cross each candidate lane in both directions after a long run of near misses.
    for letters, key in [('ab', 'abaaab'), ('аб', 'абаааб')]:
        edge, needle = letters.encode() * 71, key.encode()
        for pad in range(64):
            text = edge + b'_' * pad + needle + b'_' * (63 - pad) + edge
            put(text, (0, len(text)), needle, (0, len(needle)))
    for text in [b'',b'a',b'aaaaabaaaaa',b'ababababa','aé中🙂πé中🙂'.encode(),b'x\0xy\0x']:
        boundaries=[i for i in range(len(text)+1) if i==len(text) or text[i]&192!=128]
        spans=[(i,j) for i in boundaries for j in boundaries if j>=i]
        for hay,needle in product(spans,repeat=2):
            put(text,hay,text,needle,True)
    for text in [b'',b'\x80',b'\xe2\x82','á中🙂'.encode(),b'abc']:
        for lo,hi in product([0,1,2,len(text),len(text)+1],repeat=2):
            put(text,(lo,hi),text,(0,len(text)),True)
            put(b'!'+text,(1,len(text)+1),text,(lo,hi))
    return sorted(rows)


def qualify(issuer,out):
    q,frames=compare(issuer,out,'search',cases(),source_name='literal')
    word=lambda f,i:int.from_bytes(f[8*i:8*i+8],'little')
    q.update(matches=sum(word(f,0)==0 for f in frames),absent=sum(word(f,0)==1 for f in frames),
             different_forward_reverse=sum(word(f,1)!=word(f,2) for f in frames),
             same_owner_frames=sum(word(f,6)&2!=0 for f in frames))
    src=HERE/'search-wrong-owner.vive';bins=issuer/'.lake/build/bin';q['wrong_owner']={}
    for route,cmd in [('check',[bins/'vive','check',src]),('reference',[bins/'nativeC','reference',src,'other_root']),
                      ('export',[bins/'nativeC','export',src,'other_root','vive_bad'])]:
        row=subprocess.run(cmd,capture_output=True,text=True)
        assert row.returncode==1 and 'scoped record belongs to a different view' in row.stderr,(route,row.stderr)
        q['wrong_owner'][route]=row.stderr.strip()
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
