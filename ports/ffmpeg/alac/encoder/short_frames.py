"""Check tiny final ALAC frames under each active LPC backend, including original buffer overruns."""
import argparse,json,platform,struct,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parents[1]))
from alac.encoder.check import apple_order,client,digest,frames,run

def grade(apps,apple):
    result=[]
    for n in (1,2,3,4,5,6,7,8,15,16,29,30,31,32,33):
        for depth in (16,24):
            data,pcm=frames(depth,2,(4096,n))
            for lo,hi in ((1,1),(4,6),(1,30),(30,30)):
                for cpu in (("0","sse2","avx2") if platform.machine() in ("x86_64","AMD64") else ("0",)):
                    opts=dict(orders=(lo,hi),ALAC_CPU=cpu);native=run(apps[0],depth,2,2,data,unsafe=True,**opts)
                    z=[run(exe,depth,2,2,data,**opts) for exe in apps[1:]];assert all(v==z[0] for v in z);pk,events,notes=z[0]
                    assert len(pk)==5 and pk[-2]==pk[1] and pk[-1]==data[0][1][0],(n,depth,lo,hi,cpu,digest(z[0]))
                    wire=b''.join(struct.pack('>I',len(v))+v for v in pk[:3]);outs=subprocess.check_output([apple],input=wire);assert outs==apple_order(pcm,depth,2),(n,depth,lo,hi,cpu,len(pcm),len(outs))
                    if not native['rc']:
                        base=run(apps[0],depth,2,2,data,**opts);assert base==z[0],(n,depth,lo,hi,cpu,digest(base),digest(z[0]));native='matched'
                    else:
                        assert 'put_bits buffer too small' in native['notes'] or 'AddressSanitizer' in native['notes'] or 'Assertion' in native['notes'],(n,depth,lo,hi,cpu,native)
                        native={'rc':native['rc'],'diagnostics':native['notes'][-1600:]}
                    result.append(dict(samples=n,depth=depth,minimum=lo,maximum=hi,cpu=cpu,stock=native,pcm=len(pcm),last_packet=len(pk[2])))
    for depth in (16,24):
        for ch in range(1,9):
            data,_=frames(depth,ch,(0,))
            for mode in ('direct','public'):
                for level in (0,1,2):
                    rows=[run(exe,depth,ch,level,data,mode=mode) for exe in apps[1:]];assert all(v==rows[0] for v in rows)
                    pk,ev,_=rows[0];assert ev['CALL'][0][3]==1 and pk[1]==pk[-2] and pk[-1]==b''
                    wire=b''.join(struct.pack('>I',len(v))+v for v in pk[:2]);assert subprocess.check_output([apple],input=wire)==b''
                    base=run(apps[0],depth,ch,level,data,mode=mode,unsafe=True)
                    if not base['rc']:
                        assert run(apps[0],depth,ch,level,data,mode=mode)==rows[0],(depth,ch,level,mode,digest(rows[0]));base='matched'
                    else:
                        assert any(note in base['notes'] for note in ('Assertion','AddressSanitizer','put_bits buffer too small')),(depth,ch,level,mode,base)
                    result.append(dict(samples=0,depth=depth,channels=ch,level=level,mode=mode,stock=base,pcm=0,last_packet=len(pk[1])))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--build',type=Path,required=True);p.add_argument('--report',type=Path,required=True);p.add_argument('--apple',type=Path,required=True);p.add_argument('--hooks',type=Path);a=p.parse_args()
    cases=grade([client(ff,ff/'alac-short-api') for ff in (a.build/'stock',a.build/'vive',a.hooks or a.build/'hooks/vive')],a.apple);a.report.write_text(json.dumps(cases,indent=2)+'\n');print(len(cases),sum(c['stock']!='matched' for c in cases))
