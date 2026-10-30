"""Compare complete muxed bytes, packet lifetimes and AVIO error paths by registration."""
from pathlib import Path
import argparse
import json
import re
import subprocess

VIDEO = {'avs2','avs3','cavsvideo','dirac','dnxhd','evc','h261','mjpeg','rawvideo','vc1'}


def execute(args, data=None):
    return subprocess.run(list(map(str,args)),input=data,capture_output=True)


def require(p, args):
    if p.returncode:raise RuntimeError((args,p.returncode,p.stderr.decode(errors='replace')[-750:]))


def public_args(case):
    opts=sum((['-'+k,v] for k,v in case['options'].items()),[])
    return [*(['-f',case['demux']] if case['demux'] else []),*opts,'-i',case['path']]


def grade(name, case, build, out, decoder, limit=8, default_codec=None, extension_build=None):
    trace={};out.mkdir(exist_ok=True,parents=True)
    def api(arm,mode,direct=1,fail=0):
        opts=':'.join(k+'='+v for k,v in case['options'].items())
        args=[build/('packets-'+arm),name,case['demux'],case['path'],opts,mode,direct,fail,limit]
        r=execute(args);require(r,args)
        return r.stdout,r.stderr.decode()
    orig,ref=api('stock','expected')
    sizes=[int(r.split()[2]) for r in ref.splitlines() if r.startswith('packet ')]
    assert sizes and sum(sizes)==len(orig),(name,sizes,len(orig))
    parts=[];at=0
    for n in sizes:parts.append(orig[at:at+n]);at+=n
    changed=b''.join(p[1:] for p in parts)
    assert changed!=orig and len(orig)-len(changed)==sum(n>0 for n in sizes)
    for mode,direct,fail in [('normal',1,0),('normal',0,0),('interleaved',1,0),('interleaved',0,0),
                             ('callback',1,1),('normal',1,1),('interleaved',1,1),('normal',0,1),('wrong',1,0)]:
        native=api('stock',mode,direct,fail);checked=api('vive',mode,direct,fail)
        assert native==checked,(name,mode,direct,fail,native[1],checked[1])
        if not fail and mode!='wrong':assert native[0]==orig,(name,mode)
        if mode=='callback' and fail:
            assert any(l.split()[-2:]==['0','-28'] for l in native[1].splitlines() if l.startswith('packet ')),native[1]
        if mode=='normal' and fail:
            assert any(l.split()[2]=='-28' for l in native[1].splitlines() if l.startswith('trailer ')),native[1]
        trace[f'{mode}-{direct}-{fail}']=dict(bytes=len(native[0]),trace=native[1].splitlines())
    control,mt=api('control','normal')
    assert control==changed,(name,'control',len(control),len(changed))
    ff={'stock':build/'stock/ffmpeg','vive':build/'vive/ffmpeg','control':build/'ffmpeg-control'}
    commands={};kind='v' if name in VIDEO else 'a'
    for arm,exe in ff.items():
        expected=changed if arm=='control' else orig
        for form in ('file','pipe'):
            dst=out/(arm+'.'+name) if form=='file' else 'pipe:1'
            args=[exe,'-nostdin','-hide_banner','-v','error','-y','-copyts',*public_args(case),
                  '-map','0:'+kind+':0','-frames:'+kind,str(limit),'-c','copy',*(['-copyinkf'] if name=='dfpwm' else []),'-f',name,dst]
            r=execute(args);require(r,args)
            actual=dst.read_bytes() if form=='file' else r.stdout
            assert actual==expected,(name,arm,form,len(actual),len(expected))
            commands[f'{arm}-{form}']=dict(bytes=len(actual),stderr=r.stderr.decode(errors='replace'),status=r.returncode)
    if name in ('rawvideo', 'h261', 'mjpeg'):
        def encode(exe, *codec, fmt=name):
            args = [exe, '-nostdin', '-v', 'error', *public_args(case), '-map', '0:v:0',
                    '-frames:v', str(limit), '-threads:v', '1', *codec, '-f', fmt, 'pipe:1']
            result = execute(args)
            require(result, args)
            return result.stdout
        original = encode(ff['stock'])
        assert original and encode(ff['vive']) == original
        commands['implicit-video-encoder'] = {'bytes': len(original)}
        if default_codec:
            alternate = encode(default_codec / 'vive/ffmpeg')
            assert alternate == encode(ff['stock'], '-c:v', 'ffv1', fmt='rawvideo') != original
            commands['changed-default-ffv1'] = {'bytes': len(alternate)}
    if name == 'rawvideo' and extension_build:
        target = out / 'guessed.viveraw'
        options = ['-nostdin', '-v', 'error', '-y', *public_args(case), '-map', '0:v:0',
                   '-frames:v', str(limit), '-threads:v', '1', target]
        refused = execute([ff['stock'], *options])
        assert refused.returncode != 0
        selected = execute([extension_build / 'vive/ffmpeg', *options])
        require(selected, options)
        assert target.read_bytes() == original
        commands['unforced-extension'] = {'bytes': len(original), 'stock_status': refused.returncode}
    if name=='dfpwm':
        for arm,exe in ff.items():
            args=[exe,'-nostdin','-v','error','-copyts',*public_args(case),'-map','0:a:0','-c','copy','-f',name,'pipe:1']
            r=execute(args);require(r,args)
            assert not r.stdout
            commands[arm+'-default-nonkey']=dict(bytes=0,status=r.returncode,stderr=r.stderr.decode())
    probeopts=case['options'].copy() if case['demux']==name else {}
    if name=='codec2raw':probeopts={'mode':'3200'}
    opts=sum((['-'+k,v] for k,v in probeopts.items()),[])
    d=decoder if name=='codec2raw' else ff['stock']
    inputs=['-f',name,*opts,'-i','pipe:0']
    args=[d,'-nostdin','-v','error','-threads','1',*inputs,'-map','0:'+kind+':0','-threads','1',
          *(['-c:v','rawvideo','-f','rawvideo'] if kind=='v' else ['-c:a','pcm_s32le','-f','s32le']),'pipe:1']
    dec=execute(args,orig);other=execute(args,(out/('vive.'+name)).read_bytes())
    assert (dec.returncode,dec.stdout)==(other.returncode,other.stdout)
    decoded=dict(decoder=str(d),status=dec.returncode,bytes=len(dec.stdout),stderr=re.sub(rb' @ 0x[0-9a-fA-F]+',b' @ PTR',dec.stderr).decode(errors='replace')[:1200])
    if name not in ('avs2','avs3','evc'):
        assert dec.returncode==0 and dec.stdout,(name,decoded)
    report=dict(format=name,input=case,codec=ref.splitlines()[0].split()[2],packets=len(parts),packet_sizes=sizes,payload_bytes=len(orig),
                source_control_bytes=len(changed),source_control_trace=mt.splitlines(),decoded=decoded,commands=commands,api=trace)
    (out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for opt in ('cases','build','work','codec2_decoder'):p.add_argument('--'+opt.replace('_','-'),dest=opt,type=Path,required=True)
    p.add_argument('--names',nargs='*')
    p.add_argument('--default-codec-build', type=Path)
    p.add_argument('--rawvideo-extension-build', type=Path)
    p.add_argument('--h261-default-build', type=Path)
    p.add_argument('--mjpeg-default-build', type=Path)
    a=p.parse_args();cases=json.loads(a.cases.read_text());errs={}
    controls = {'rawvideo': a.default_codec_build, 'h261': a.h261_default_build,
                'mjpeg': a.mjpeg_default_build}
    for name,c in cases.items():
        if a.names and name not in a.names:continue
        try:
            r=grade(name,c,a.build.resolve(),a.work/name,a.codec2_decoder,default_codec=controls.get(name),
                    extension_build=a.rawvideo_extension_build)
            print(name,r['packets'],r['payload_bytes'],r['decoded']['status'],r['decoded']['bytes'],flush=True)
        except Exception as e:
            errs[name]=str(e);print('FAIL',name,str(e)[:500],flush=True)
    (a.work/'errors.json').write_text(json.dumps(errs,indent=2)+'\n')
    if errs:raise SystemExit(1)
