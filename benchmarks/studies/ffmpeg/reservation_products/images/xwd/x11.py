from pathlib import Path
import json,os,select,subprocess
r=Path(__file__).resolve().parents[1];base=r/'card/xorg';base.mkdir(parents=True,exist_ok=True)
subprocess.run(['clang-18','-O2',r/'operators/x11.c','-lX11','-o',base/'draw'],check=True)
records={}
for depth in (8,15,16,24):
    for w,h in [(53,37),(319,187)]if depth in (8,24)else [(53,37)]:
        name=f'xorg-{w}x{h}-{depth}';a=base/name;a.mkdir(exist_ok=True);rd,wr=os.pipe()
        with (a/'server.log').open('wb')as logfile:
            cmd=['Xvfb','-displayfd',str(wr),'-screen','0',f'{w}x{h}x{depth}','-nolisten','tcp','-nocursor','-ac','-fbdir',str(a)]
            p=subprocess.Popen(cmd,pass_fds=(wr,),stdout=logfile,stderr=logfile);os.close(wr)
            try:
                if not select.select([rd],[],[],10)[0]:raise RuntimeError(name+' display initialization')
                display=os.read(rd,20).decode().strip();assert display,(name,(a/'server.log').read_text())
                used=subprocess.check_output([base/'draw',':'+display,a,a/'pixels.rgb',a/'indices.u32be'],text=True)
                assert (a/'server.xwd').stat().st_size>=100 and (a/'pixels.rgb').stat().st_size==w*h*3
                records[name]={'source':'X.org Xvfb framebuffer file','setup':cmd[3:],'observed':used.strip(),'rgb_source':'XGetImage / XGetPixel / XQueryColors','bytes':(a/'server.xwd').stat().st_size,'width':w,'height':h,'depth':depth}
            finally:
                os.close(rd);p.terminate();p.wait()
(base/'SOURCE.json').write_text(json.dumps(records,indent=2)+'\n');print(records,flush=True)
