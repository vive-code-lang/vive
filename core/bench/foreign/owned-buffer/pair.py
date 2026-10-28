"""Two independently anchored workers submit the same generation and end in reverse order."""
import errno
import itertools
import sys

def check(core, here, work, run, profiles):
    source=work/'pair.vive'
    source.write_text((here/'read.vive').read_text()+(here/'pair.vive.inc').read_text())
    code=run([core/'.lake/build/bin/nativeC','export',source,'pair','vive_read_pair','--trust-foreign-module',source]).stdout
    (work/'pair.c').write_text(code)
    gens=(0,1,2**40+7,2**63+9,2**64-1)
    shapes=((8,3,0,0),(1,8,0,0),(0,7,0,0),(8,0,0,1),(0,0,1,0),(0,0,1,1))
    inputs=[(g,0x0F1E2D3C4B5A6978,0xABBA988976655443,0x123456789ABCDEF0^g,
             0xEFCDAB9078563412^g,*shape) for g,shape in itertools.product(gens,shapes)]
    raw=''.join(' '.join(map(str,x))+'\n' for x in inputs)
    (work/'pair-inputs.tsv').write_text(raw)
    def value(initial,payload,width,error):
        v=bytearray(initial.to_bytes(8,sys.byteorder))
        if not error: v[:width]=payload.to_bytes(8,sys.byteorder)[:width]
        return int.from_bytes(v,sys.byteorder)
    for name,cc,flags in profiles:
        exe=work/('pair-'+name)
        run([cc,'-std=c11',*flags,'-I',core/'runtime','-I',work,here/'pair_host.c','-pthread','-o',exe])
        out=run([exe],input=raw).stdout
        (work/('pair-'+name+'.tsv')).write_text(out)
        rows=[list(map(int,x.split())) for x in out.splitlines()]
        assert len(rows)==len(inputs)
        for expected,row in zip(inputs,rows):
            g,s0,s1,p0,p1,w0,w1,e0,e1=expected
            assert row[:3]==[g,value(s0,p0,w0,e0),value(s1,p1,w1,e1)] and row[-3:]==[2,2,1]
            assert row[3] and row[4] and row[3]!=row[4]
            for i,(width,error) in enumerate(((w0,e0),(w1,e1))):
                item=row[5+5*i:10+5*i]
                assert item[:3]==[row[3+i]]*3
                assert item[3:]==([-1,errno.EBADF] if error else [width,0])
            host=row[15]
            tids=[]
            for i in range(2):
                tid,start,finish,joined,published=row[16+5*i:21+5*i]
                assert host>0 and tid>0 and tid!=host and 0<start<=finish<=joined<=published
                tids.append(tid)
            assert tids[0]!=tids[1]
            assert row[-5:-3]==[row[4],row[3]]
        print(name,len(rows),'same-generation pairs with two owned backing addresses')
