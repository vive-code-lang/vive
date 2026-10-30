"""Compare literal prefix/suffix and both borrowed strip results with Rust."""
from pathlib import Path
import json
import subprocess
import sys
from check import HERE,MAX
from text_history import compare

def histories():
    rows=set()
    def add(text,hay,pattern,needle,same=False):
        positions=sum(n<<(16*i) for i,n in enumerate((*hay,*needle)))
        raw=text if same else text+pattern
        for side in (0,1):
            rows.add((len(text),positions,side+2*same,MAX,raw))
    patterns=[b'',b'\0',b'abc',b'01234567',b'A'*9,b'x'*16,b'A'*31,b'01'*32+b'2',
              'é'.encode(),'中🙂'.encode(),('A¢中🙂πB'*3).encode()]
    for first in range(8):
        for start in range(8):
            for word in patterns:
                pattern=b'_'*start+word+b'!'
                needle=(start,start+len(word))
                for middle in (word+b'+',b'+'+word,word,word+b'+'+word,b'-'+word+b'+'):
                    text=b'x'*first+middle+b'#'
                    hay=(first,first+len(middle))
                    add(text,hay,pattern,needle)
                    add(text,hay,text,(first,min(hay[1],first+len(word))),True)
    # Cross complete sixteen-word groups, the last partial word and all alignment pairs.
    long=bytes(33+(i*29)%89 for i in range(385))
    for first in range(8):
        text=b'_'*first+long+b'#'
        hay=(first,first+len(long))
        add(text,hay,text,hay,True)
        for start in range(8):
            needle=(start,start+len(long))
            for mismatch in (None,0,7,8,126,127,128,129,254,255,256,257,383,384):
                pattern=bytearray(b'.'*start+long+b'!')
                if mismatch is not None:
                    pattern[start+mismatch]^=1
                add(text,hay,bytes(pattern),needle)
    for raw in [b'',b'abc','á中🙂\0Z'.encode(),b'a'*17,b'\x80',b'\xf0\x90']:
        ends=sorted({0,1,2,len(raw)//2,len(raw),len(raw)+1})
        for lo in ends:
            for hi in ends:
                add(raw,(lo,hi),raw,(0,len(raw)),True)
                add(b'\0'+raw,(1,1+len(raw)),raw,(lo,hi))
    return sorted(rows)

def qualify(issuer,out):
    q,frames=compare(issuer,out,'literal',histories())
    def word(frame,index):
        return int.from_bytes(frame[8*index:8*index+8],'little')
    q.update(matched_strips=sum(f[0]==0 for f in frames),absent_strips=sum(f[0]!=0 for f in frames),
             prefix_matches=sum(word(f,1) for f in frames),suffix_matches=sum(word(f,2) for f in frames),
             same_owner_frames=sum(word(f,6)>=2 for f in frames))
    f=HERE/'literal-wrong-owner.vive';bins=issuer/'.lake/build/bin';q['wrong_owner']={}
    for name,cmd in [('check',[bins/'vive','check',f]),('reference',[bins/'nativeC','reference',f,'wrong_owner']),
                     ('export',[bins/'nativeC','export',f,'wrong_owner','bad'])]:
        row=subprocess.run(cmd,capture_output=True,text=True)
        assert row.returncode==1 and 'scoped record belongs to a different view' in row.stderr,(name,row.stderr)
        q['wrong_owner'][name]=row.stderr.strip()
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
