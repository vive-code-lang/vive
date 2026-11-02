"""Link the original equal-address or multi-descriptor image controls against their FFmpeg SDK."""
from pathlib import Path
import json
import os
import shlex
import shutil
import subprocess

from reservation_products import studies
from reservation_products.prepare import stage
from reservation_products.images.build import build as build_foundation, command, product, provider as emit_provider

HERE=Path(__file__).resolve().parent


class Controls:
    def __init__(self,study,args):
        self.study=study
        self.args=args
        self.family=studies()[study.manifest['foundation']]
        self.base=self.family.output(args.cache)
        self.out=study.output(args.cache)/'controls'
        self.out.mkdir(parents=True,exist_ok=True)
        self.log=self.out/'build.log'
        self.project=self.family.source(args.sources,'port')
        self.generated=self.out/'providers'
        changes = study.source(args.sources,'variants')
        for variant in (study.directory/'changes').iterdir():
            project = self.out/'source'/variant.name
            shutil.copytree(self.project,project,dirs_exist_ok=True)
            shutil.copytree(changes/variant.name,project,dirs_exist_ok=True)
            target = self.generated/variant.name
            target.mkdir(parents=True,exist_ok=True)
            emit_provider(self.family,args,project,target)
        self.sdk=self.base/'checked/build'
        env=os.environ|dict(PKG_CONFIG_PATH=str(self.base/'checked/prefix/lib/pkgconfig'))
        self.flags=['-L'+str(self.base/'checked/provider'),*shlex.split(subprocess.check_output(
            ['pkg-config','--static','--cflags','--libs','libavcodec','libavutil'],env=env,text=True))]

    def call(self,argv,cwd=None):
        command(argv,cwd or self.out,self.log)

    def provider(self,arm):
        if arm=='old':
            return self.base/'checked/provider'
        dest=self.generated/arm
        for source in sorted(dest.glob('*.c')):
            self.call([self.args.cc,'-std=c11','-O2','-fPIC','-I',self.project/'core/runtime','-include',
                       dest/'include'/self.family.manifest['header'],'-c',source,'-o',source.with_suffix('.o')])
        return dest

    def recipe(self,base,dependency,product):
        dry=subprocess.check_output(['make','--no-print-directory','-snW',dependency,'V=1',product],cwd=base,text=True)
        return shlex.split(next(line for line in dry.splitlines() if ' -o '+product+' ' in line))

    def codec(self,stem,variant,body=None,sdk=None):
        sdk=sdk or self.sdk
        dep='src/libavcodec/'+stem+'.c'; target='libavcodec/'+stem+'.o'
        cmd=self.recipe(sdk,dep,target); obj=self.out/(variant+'-'+stem+'.o')
        for flag,path in [('-o',obj),('-MT',obj),('-MF',obj.with_suffix('.d'))]:
            cmd[cmd.index(flag)+1]=str(path)
        if body is not None:
            src=obj.with_suffix('.c');src.write_text(body)
            cmd[cmd.index(dep)]=str(src)
            cmd.insert(1,'-I'+str((sdk/'src/libavcodec').resolve()))
        else:
            cmd.insert(1,'-I'+str(self.generated/variant/'include'))
        self.call(cmd,sdk)
        return obj

    def rename(self,source,name,mapping):
        dest=self.out/(name+'.o')
        opts=[arg for old,new in mapping.items() for arg in ('--redefine-sym',old+'='+new)]
        self.call(['objcopy',*opts,source,dest]);return dest

    def link(self,source,target,objects,include=(),extra=()):
        self.call([self.args.cc,'-O3',*extra,*['-I'+str(p)for p in include],source,*objects,*self.flags,'-o',target],self.sdk)

    def qualify(self,role,objects,body,extra=()):
        includes=self.out/('headers-'+role);includes.mkdir(exist_ok=True)
        (includes/'selected_codec.h').write_text(body+'\n')
        self.link(HERE/'qualify.c',self.out/('qualify-'+role),objects,[includes,self.sdk,self.sdk/'src'],extra)

    def program(self,arm,objects,sdk=None):
        sdk=sdk or self.sdk
        cmd=self.recipe(sdk,'fftools/ffmpeg.o','ffmpeg_g');cmd[cmd.index('-o')+1]=str(self.out/('ffmpeg-'+arm))
        cmd[1:1]=list(map(str,objects));self.call(cmd,sdk)


def fixed_sgi(b):
    arms={'base':b.base/'checked/provider','split':b.generated/'split','blocks64':b.generated/'blocks64',
          'standardhybrid':b.generated/'selected'}
    functions={};lengths={}
    for arm,p in arms.items():
        obj=b.out/(arm+'-section.o');binary=b.out/(arm+'-text.bin')
        b.call([b.args.cc,'-std=c11','-O2','-fPIC','-ffunction-sections','-I',b.project/'core/runtime','-include',
                p/'include/sgi_vive.h','-c',p/'sgi_decode_row.c','-o',obj]);b.call(['objcopy','--dump-section','.text.vive_sgi_decode_row='+str(binary),obj,b.out/(arm+'-copy.o')]);functions[arm]=obj;lengths[arm]=binary.stat().st_size
    layouts={}
    for arm,obj in functions.items():
        n=max(lengths.values())-lengths[arm];asm=b.out/(arm+'.s');asm.write_text('.section .text.vive_sgi_decode_row,"ax",@progbits\n'+('.space '+str(n)+',0x90\n' if n else '')+'.section .note.GNU-stack,"",@progbits\n')
        pad=b.out/(arm+'-pad.o');row=b.out/(arm+'-row.o');b.call(['as','-o',pad,asm]);b.call(['ld','-r','-o',row,obj,pad]);exe=b.out/arm
        b.link(b.family.directory/'bench.c',exe,[row],extra=['-no-pie'])
        layouts[arm]=[(x[2],x[0]) for line in subprocess.check_output(['nm','-n','--defined-only',exe],text=True).splitlines() if len(x:=line.split())==3 and x[1] in ('t','T')]
        b.qualify(arm,[row],'static const AVCodec *selected_codec(int enc,const char *role) { return avcodec_find_decoder(AV_CODEC_ID_SGI); }',['-no-pie'])
    if any(layout!=layouts['base'] for layout in layouts.values()):
        raise RuntimeError('SGI linked function addresses diverged')
    return dict(text_symbols=len(layouts['base']),checked_text_sizes=lengths,shared_size=max(lengths.values()))


def trial_descriptors(b):
    sun=b.family.id=='sunrast'
    stem,symbol,row,local=('sunrastenc','ff_sunrast_encoder','sun_encode_row','sun_row_') if sun else ('targa','ff_targa_decoder','tga_unpack_row','tga_private_')
    prefix='ff_sun_trial_' if sun else 'ff_targa_trial_'
    objects=[];whole={}
    for arm in b.study.manifest['arms']:
        if arm=='c':
            codec=b.base/'repaired/build/libavcodec'/(stem+'.o');provider=None
        else:
            provider=b.provider(arm)
            codec=b.sdk/'libavcodec'/(stem+'.o') if sun or arm=='old' else b.codec(stem,arm)
        names={symbol:prefix+arm}
        if provider:names['vive_'+row]=local+arm
        objects.append(b.rename(codec,arm+'-descriptor',names))
        if provider:
            objects.append(b.rename(provider/(row+'.o'),arm+'-row',{'vive_'+row:local+arm}))
        if not sun:
            if arm=='c':whole[arm]=b.base/'repaired/ffmpeg'
            elif arm=='old':whole[arm]=b.base/'checked/ffmpeg'
            else:
                b.program(arm,[codec,*sorted(provider.glob('*.o'))]);whole[arm]=b.out/('ffmpeg-'+arm)
    b.link(b.study.directory/'same.c',b.out/'same',objects,[b.sdk,b.sdk/'src'])
    arms=list(b.study.manifest['arms']);body='#include "libavcodec/codec_internal.h"\n'+''.join('extern const FFCodec '+prefix+k+';\n'for k in arms)+'static const AVCodec *selected_codec(int enc,const char *role) {\n'+''.join('if (!strcmp(role,"'+k+'")) return &'+prefix+k+'.p;\n' for k in arms)+'return NULL;\n}'
    b.qualify('same',objects,body)
    for arm in arms:
        (b.out/arm).unlink(missing_ok=True);(b.out/arm).symlink_to('same')
        if arm in whole and not (b.out/('ffmpeg-'+arm)).exists():(b.out/('ffmpeg-'+arm)).symlink_to(whole[arm])
    symbols=subprocess.check_output(['nm','-n',b.out/'same'],text=True).splitlines()
    return {'descriptors':{s.split()[-1]:s.split()[0]for s in symbols if prefix in s}}


def build(study,args):
    family=studies()[study.manifest['foundation']];stage(family,args.repo,args.sources)
    if not all((family.output(args.cache)/arm/'bench').is_file() for arm in family.manifest['arms']):
        args.arm=[];build_foundation(family,args)
    b=Controls(study,args)
    if family.id=='sgi':receipt=fixed_sgi(b)
    elif family.id=='xwd':
        from reservation_products.images.xwd_controls import link
        receipt=link(b)
    else:receipt=trial_descriptors(b)
    issued=b.provider('selected')
    b.call(['ar','rcs',issued/('libvive_'+family.manifest['port']+'.a'),*sorted(issued.glob('*.o'))])
    product(family,args,b.project,b.out/'normal-selected','checked',issued,study.manifest['source_revision'])
    if family.id=='sunrast':
        product(family,args,b.project,b.out/'pristine','stock')
    (b.out/'registered.json').write_text(json.dumps(dict(ffmpeg_revision='n8.1.1',port_base=study.manifest['source_revision'],core_revision=study.manifest['original_core'],**receipt),indent=2)+'\n')
