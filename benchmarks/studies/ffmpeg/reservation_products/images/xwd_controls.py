"""Reissue XWD descriptors at fixed parser and CLI addresses, including the rectangle controls."""
from pathlib import Path
import re
import subprocess


def link(b):
    roles=list(b.study.manifest['arms']);codecs=['xwddec','xwdenc']
    roots=['xwd_write_header','xwd_write_palette','xwd_encode_row','xwd_decode_row','xwd_read_palette']
    objects={}
    for role in roles:
        if role in ('native','repaired'):
            sdk=b.base/('stock' if role=='native' else 'repaired')/'build'
            inputs=[sdk/'libavcodec'/(p+'.o') for p in codecs]
        else:
            variant={'signed':'old','palette':'palette','rectangular':'rectangular','tight':'selected'}[role]
            provider=b.provider(variant)
            inputs=[b.sdk/'libavcodec'/(p+'.o') for p in codecs] if role in ('signed','palette') else [b.codec(p,variant)for p in codecs]
            inputs.extend(provider/(p+'.o') for p in roots)
        syms=['ff_xwd_encoder','ff_xwd_decoder']+([] if role in ('native','repaired') else ['vive_'+p for p in roots])
        mapping={s:s+'_'+role for s in syms}
        objects[role]=[b.rename(p,role+'-'+str(i),mapping)for i,p in enumerate(inputs)]
    all_objects=[p for a in objects.values() for p in a]
    stock=b.base/'stock/build';wrappers=[];decls=[];choices=[]
    for op,stem,args,params in [('decode','xwddec','AVCodecContext *ctx, AVFrame *f, int *got, AVPacket *p','ctx, f, got, p'),
                               ('encode','xwdenc','AVCodecContext *ctx, AVPacket *p, const AVFrame *f, int *got','ctx, p, f, got')]:
        source=(stock/'src/libavcodec'/(stem+'.c')).read_text()
        a=source.index('static int xwd_'+op+'_frame');z=source.index('const FFCodec ff_xwd_',a)
        names=['ff_xwd_'+op+'r_'+role for role in roles]
        declarations=''.join('extern const FFCodec '+name+';\n'for name in names)
        body='#include <stdlib.h>\n#include <string.h>\n'+declarations+'static const FFCodec *selected;\n__attribute__((constructor)) static void select_xwd_actor(void) {\nconst char *name=getenv("XWD_ACTOR");\n'+''.join('if(name && !strcmp(name,"'+role+'")) { selected=&'+name+'; return; }\n'for role,name in zip(roles,names))+'abort();\n}\nstatic int xwd_'+op+'_frame('+args+') { return selected->cb.'+op+'('+params+'); }\n\n'
        wrappers.append(b.codec(stem,'dispatch',source[:a]+body+source[z:],sdk=stock));decls.append(declarations)
        choices.extend('if (enc == '+str(int(op=='encode'))+' && !strcmp(role,"'+role+'")) return &'+name+'.p;\n'for role,name in zip(roles,names))
    b.program('shared',[*all_objects,*wrappers],sdk=stock)
    for role in roles:
        f=b.out/role;f.unlink(missing_ok=True);f.symlink_to('ffmpeg-shared')
    b.qualify('same',all_objects,'#include "libavcodec/codec_internal.h"\n'+''.join(decls)+'static const AVCodec *selected_codec(int enc,const char *role){\n'+''.join(choices)+'return NULL;\n}')
    original=(b.study.directory/'cross.c').read_text()
    for control in ('palette','rectangular','tight'):
        actors=['native','repaired','signed',control];names=dict(zip(['stock','fix','old','fast'],actors))
        src=b.out/('cross-'+control+'.c');src.write_text(re.sub(r'\b(stock|fix|old|fast)\b',lambda m:names[m[0]],original))
        b.link(src,b.out/('cross-'+control),[p for actor in actors for p in objects[actor]])
    lines=subprocess.check_output(['nm','-n','--defined-only',b.out/'ffmpeg-shared'],text=True).splitlines()
    symbols={s.split()[-1]:s.split()[0] for s in lines if ' ff_xwd_' in s or s.endswith(' xwd_parse')}
    for direction in ('encoder','decoder'):
        if len({symbols['ff_xwd_'+direction+'_'+role] for role in roles})!=len(roles):
            raise RuntimeError('XWD codec descriptor addresses overlap')
    return dict(symbols=symbols,parser=symbols['xwd_parse'])
