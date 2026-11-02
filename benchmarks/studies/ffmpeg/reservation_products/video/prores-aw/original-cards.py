from pathlib import Path
import array,json
r=Path(__file__).resolve().parents[1];d=r/'card/raw';d.mkdir(parents=True,exist_ok=True);cases={}
for w,h in [(2,1),(8,7),(16,16),(18,17),(32,32),(34,33),(130,49),(256,144),(320,180)]:
    for fmt in ('yuv422p10le','yuv444p10le','yuva444p10le'):
        for pat in ('flat','structured','noise'):
            values=array.array('H');state=31337
            for p in range(4 if fmt.startswith('yuva') else 3):
                pw=w//2 if fmt.startswith('yuv422')and p in (1,2) else w
                for y in range(h):
                    for x in range(pw):
                        state=(state*1664525+1013904223)&0xffffffff
                        sample=(64 if p==3 else 512)if pat=='flat'else (7*x+13*y+71*p+((x//5)^(y//3))*46)&1023 if pat=='structured'else state>>22
                        values.append(sample)
            name=f'{w}x{h}-{fmt}-{pat}';(d/(name+'.raw')).write_bytes(values.tobytes());cases[name]=dict(w=w,h=h,fmt=fmt,pat=pat)
(r/'card/cases.json').write_text(json.dumps(cases,indent=2)+'\n')
