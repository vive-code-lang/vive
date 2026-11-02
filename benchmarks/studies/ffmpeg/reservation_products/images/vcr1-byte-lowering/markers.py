"""Count the changed luma and untouched chroma bytes in the two deliberate registered markers."""
import json
import subprocess


def qualify(study,actors,case,film,packets,image,work):
    plane = case['width']*case['height']
    chroma = plane//16
    stride = plane+2*chroma
    records = []
    for origin in ('release','git'):
        for role,expected in study.manifest['markers'].items():
            exe = actors[origin+'-'+role]
            for route in ('file','stdin','resident'):
                args = [exe,'-nostdin','-v','error','-threads','1','-f','avi','-i','pipe:0' if route=='stdin' else film,
                        '-map','0:v:0','-an','-threads','1','-c:v','rawvideo','-pix_fmt','yuv410p','-f','rawvideo','pipe:1']
                if route=='resident':
                    args = [exe.with_name('resident'),'1',packets]
                observed = subprocess.check_output(args,input=film.read_bytes() if route=='stdin' else None)
                if len(observed)!=len(image):
                    raise ValueError(f'{origin} {role} {route} omitted a registered VCR1 plane')
                diffs = [0,0,0]
                for i in range(0,len(image),stride):
                    for j,(lo,hi) in enumerate(((0,plane),(plane,plane+chroma),(plane+chroma,stride))):
                        diffs[j] += sum(a!=b for a,b in zip(image[i+lo:i+hi],observed[i+lo:i+hi]))
                if diffs!=[expected,0,0]:
                    raise ValueError(f'{origin} {role} {route} changed {diffs} Y, Cb and Cr bytes')
                records.append(dict(origin=origin,marker=role,route=route,bytes=len(image),Y_changed=diffs[0],Cb_changed=0,Cr_changed=0))
    (work/'marker-qualification.json').write_text(json.dumps(records,indent=2)+'\n')
