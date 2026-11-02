from pathlib import Path
import json,array
r=Path(__file__).resolve().parents[1];d=r/'card/raw';data=json.loads((r/'card/cases.json').read_text())
for w,h in ((1,1),(3,2),(7,15),(15,8),(17,17),(31,31),(33,35),(63,64),(128,97),(640,360)):
 for fmt in ('yuv422p10le','yuv444p10le','yuva444p10le'):
  for pattern in ('flat','structured','noise'):
    key=f'{w}x{h}-{fmt}-{pattern}';file=d/(key+'.raw');data[key]=dict(w=w,h=h,fmt=fmt,pat=pattern)
    if file.exists():continue
    a=array.array('H');rand=10037
    for p in range(4 if fmt.startswith('yuva')else 3):
      pw=(w+1)//2 if p in (1,2)and fmt.startswith('yuv422')else w
      for y in range(h):
       for x in range(pw):
        rand=(rand*1664525+1013904223)&0xffffffff
        value=(64 if p==3 else 512)if pattern=='flat'else ((5*x+11*y+43*p+((x//3)^(y//3))*17)&1023)if pattern=='structured'else rand>>22
        a.append(value)
    file.write_bytes(a.tobytes())
(r/'card/ks-cases.json').write_text(json.dumps(data,indent=2)+'\n')
