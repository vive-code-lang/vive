"""Relink only the checked JPEG-LS probe member and observe real stdin selection."""
import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def link(build, program, archive, output, recipe):
    target = program + '_g'
    command = recipe(build, 'libavformat/libavformat.a', target, ' -o ' + target + ' ')
    command[command.index('-o') + 1] = str(output)
    count = 0
    for i, word in enumerate(command):
        if word == '-lvive_imagepipe' or word.endswith('/libvive_imagepipe.a'):
            command[i] = str(archive)
            count += 1
    assert count, command
    subprocess.run(command, cwd=build, check=True)
    return command


def replay(app, data):
    result = subprocess.run([app, '-v','error','-threads','1','-i','pipe:0','-frames:v','1',
                             '-threads:v','1','-c:v','rawvideo','-pix_fmt','gray','-f','rawvideo','pipe:1'],
                            input=data, capture_output=True)
    return result.returncode, result.stdout


def grade(a):
    sys.path.insert(0,str(a.core.resolve().parent/'ports/ffmpeg'))
    from avutil.rational.build import recipe

    target=a.build/'vive'
    initial=a.build/'link/libvive_imagepipe.a'
    inputs={p.name:p.read_bytes()for p in a.samples.glob('*.jls')}
    base={name:replay(target/'ffmpeg',data) for name,data in inputs.items()}
    assert len(base)==6 and all(status==0 and pixels for status,pixels in base.values())
    controls={}
    mutations={'ignore-restart':('eq tag 0xdd -> length preset','eq tag 0xdc -> length preset'),
               'ignore-adobe':('le tag 0xef else no','le tag 0xed else no')}
    for title,(before,after) in mutations.items():
        out=a.work/title
        imagepipe=out/'imagepipe'
        imagepipe.mkdir(parents=True,exist_ok=True)
        path=imagepipe/'probe.vive'
        shutil.copyfile(HERE.parent/'jpeg_probe_markers.vive',out/'jpeg_probe_markers.vive')
        body=(HERE/'probe.vive').read_text();assert body.count(before)==1
        path.write_text(body.replace(before,after))
        generated=out/'imagepipe_jpegls.c';member=out/'imagepipe_jpegls.o'
        with generated.open('wb')as destination:
            subprocess.run([a.core/'.lake/build/bin/nativeC','export',path,'imagepipe_jpegls','vive_imagepipe_jpegls'],
                           env=os.environ|{'VIVE_STDLIB':str(a.core/'std')},stdout=destination,check=True)
        subprocess.run([a.cc,'-O2','-I'+str(a.core/'runtime'),'-c',generated,'-o',member],check=True)
        changed=out/initial.name
        shutil.copyfile(initial,changed)
        subprocess.run(['ar','rcs',changed,member],check=True)
        old=subprocess.check_output(['ar','t',initial]).splitlines()
        new=subprocess.check_output(['ar','t',changed]).splitlines()
        assert old==new
        for obj in old:
            removed=subprocess.check_output(['ar','p',initial,obj])
            replaced=subprocess.check_output(['ar','p',changed,obj])
            assert (removed!=replaced)==(obj==b'imagepipe_jpegls.o'),obj
        cmd=link(target,'ffmpeg',changed,out/'ffmpeg',recipe)
        results={}
        for name,data in inputs.items():
            status,pixels=replay(out/'ffmpeg',data)
            expected=183 if name.startswith('ilv')else 0
            assert (status,pixels)==((183,b'')if expected else base[name]),(title,name,status,len(pixels))
            results[name]={'normal_bytes':len(base[name][1]),'changed_bytes':len(pixels),'changed_status':status}
        # The real restart input's outer segments are independently removed.
        original=inputs['ilv0_rst.jls']
        assert original[2:4]==b'\xff\xdd' and original[8:10]==b'\xff\xee'
        app_length=int.from_bytes(original[10:12],'big')+2
        only_dri=original[:8]+original[8+app_length:]
        only_app=original[:2]+original[8:]
        for name,data,expected in [('only-DRI',only_dri,title=='ignore-restart'),('only-APP14',only_app,title=='ignore-adobe')]:
            normal_status,normal_pixels=replay(target/'ffmpeg',data)
            assert normal_status==0 and normal_pixels
            status,pixels=replay(out/'ffmpeg',data)
            assert (status,pixels)==((183,b'')if expected else (normal_status,normal_pixels)),(title,name,status)
            results[name]={'normal_bytes':len(normal_pixels),'changed_bytes':len(pixels),'changed_status':status}
        controls[title]={'changed_member':member.name,'other_members':len(old)-1,'cases':results,'link':shlex.join(cmd)}
    return controls


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('build','core','samples','work','report'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--cc',default='clang')
    a=p.parse_args();res=grade(a);a.report.write_text(json.dumps(res,indent=2)+'\n')
    print(len(res),'changed-source archives and registered FFmpeg CLI controls')
