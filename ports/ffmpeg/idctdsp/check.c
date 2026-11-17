/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare coefficient mutation and complete destination storage. JPEG masks
 * pixel differences by clipping, so every in-place callback is checked too. */
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/idctdsp.h"

void checked_idctdsp_init(IDCTDSPContext *, AVCodecContext *);
void checked_permutation(uint8_t *, enum idct_permutation_type);
void checked_scan(uint8_t *, const uint8_t *, const uint8_t *);

static unsigned seed=0x49444354;
static unsigned next(void){seed^=seed<<13;seed^=seed>>17;return seed^=seed<<5;}

static int transforms(IDCTDSPContext *a,IDCTDSPContext *b, int t,int word_pixels,int *calls)
{
    _Alignas(64) uint8_t block[256], check[256], pixels[384], dest[384];
    int32_t dc=next();
    int wide=!a->idct && !a->idct_add;
    for(int i=0;i<64;i++){
        int x=(int16_t)next();if(t%4==0 && (i&7))x=0;if(t%4==1)x%=1024;if(t%4==2&&i!=t%64)x=0;
        if(wide)((int32_t*)block)[a->idct_permutation[i]]=x*53;
        else ((int16_t*)block)[a->idct_permutation[i]]=x;
    }
    if(!wide)memset(block+128,dc,sizeof(block)-128);
    int pitch=16*(1+t%3), start=(t&1)?7*pitch:0, stride=(t&1)?-pitch:pitch;
    if(word_pixels && t>=3){start=(t&1)?336:0;stride=(t&1)?-33:33;}
    for(unsigned j=0;j<sizeof(pixels);j++)pixels[j]=next();
    for(int op=0;op<3;op++){
        _Alignas(64) uint8_t source[256], out[384];
        memcpy(source,block,sizeof(block));memcpy(check,block,sizeof(block));
        memcpy(out,pixels,sizeof(out));memcpy(dest,pixels,sizeof(dest));
        if(op==0){if(!a->idct)continue;a->idct((void*)source);b->idct((void*)check);}
        if(op==1){if(!a->idct_put)continue;a->idct_put(out+start,stride,(void*)source);b->idct_put(dest+start,stride,(void*)check);}
        if(op==2){if(!a->idct_add)continue;a->idct_add(out+start,stride,(void*)source);b->idct_add(dest+start,stride,(void*)check);}
        if(memcmp(source,check,sizeof(source))||memcmp(out,dest,sizeof(out))){
            fprintf(stderr,"op=%d case=%d block=%d pixels=%d ",op,t,memcmp(source,check,sizeof(source)),memcmp(out,dest,sizeof(out)));
            return 1;
        }
        (*calls)++;
    }
    return 0;
}

int main(void)
{
    static const int algorithms[]={FF_IDCT_AUTO,FF_IDCT_INT,FF_IDCT_SIMPLE,FF_IDCT_SIMPLEMMX,
        FF_IDCT_ARM,FF_IDCT_ALTIVEC,FF_IDCT_SIMPLEARM,FF_IDCT_XVID,FF_IDCT_SIMPLEARMV5TE,
        FF_IDCT_SIMPLEARMV6,FF_IDCT_FAAN,FF_IDCT_SIMPLENEON,FF_IDCT_SIMPLEAUTO,99};
    static const int depths[]={0,8,9,10,11,12,16};
    int configs=0,calls=0,clamps=0;
    int host_cpu=av_get_cpu_flags();
    const int cpu_sets[]={0,host_cpu,
#if ARCH_ARM
        host_cpu & AV_CPU_FLAG_ARMV5TE,
        host_cpu & (AV_CPU_FLAG_ARMV5TE|AV_CPU_FLAG_ARMV6),
#elif ARCH_MIPS
        host_cpu & AV_CPU_FLAG_MMI,host_cpu & AV_CPU_FLAG_MSA,
#endif
    };
    for(unsigned caps=0;caps<sizeof(cpu_sets)/sizeof(*cpu_sets);caps++){
        av_force_cpu_flags(cpu_sets[caps]);
        for(int low=0;low<4;low++) for(unsigned k=0;k<sizeof(depths)/sizeof(*depths);k++)
        for(unsigned j=0;j<sizeof(algorithms)/sizeof(*algorithms);j++) for(int profile=0;profile<3;profile++){
            AVCodecContext ctx={.idct_algo=algorithms[j],.lowres=low,.bits_per_raw_sample=depths[k],
                                .codec_id=profile==1?AV_CODEC_ID_MPEG4:AV_CODEC_ID_MJPEG,
                                .flags=profile?AV_CODEC_FLAG_BITEXACT:0};
            IDCTDSPContext a={.mpeg4_studio_profile=profile==1},b=a;
            ff_idctdsp_init(&a,&ctx);checked_idctdsp_init(&b,&ctx);
            if(a.perm_type!=b.perm_type||memcmp(a.idct_permutation,b.idct_permutation,64)||
               !!a.idct!=!!b.idct||!!a.idct_put!=!!b.idct_put||!!a.idct_add!=!!b.idct_add){
                fprintf(stderr,"layout/callback mismatch low=%d depth=%d algo=%d cpu=%d profile=%d\n",low,depths[k],algorithms[j],caps,profile);return 1;
            }
            configs++;
            for(int i=0;i<5;i++)if(transforms(&a,&b,i,!low && (depths[k]==9 || depths[k]==10 || depths[k]==12) && a.perm_type==FF_IDCT_PERM_NONE,&calls)){
                fprintf(stderr,"low=%d depth=%d algo=%d cpu=%d profile=%d layout=%d\n",low,depths[k],algorithms[j],caps,profile,a.perm_type);return 1;
            }
            if(!low&&!k&&!j&&!profile){
                for(int t=0;t<512;t++){
                    _Alignas(64) int16_t block[64];_Alignas(64) uint8_t x[272],y[272];
                    for(int i=0;i<64;i++)block[i]=next();
                    for(unsigned i=0;i<sizeof(x);i++)x[i]=next();
                    memcpy(y,x,sizeof(x));int pitch=t&1?-32:32,first=t&1?224:0;
                    switch(t%3){
                    case 0:a.put_pixels_clamped(block,x+first,pitch);b.put_pixels_clamped(block,y+first,pitch);break;
                    case 1:a.add_pixels_clamped(block,x+first,pitch);b.add_pixels_clamped(block,y+first,pitch);break;
                    case 2:a.put_signed_pixels_clamped(block,x+first,pitch);b.put_signed_pixels_clamped(block,y+first,pitch);break;
                    }
                    if(memcmp(x,y,sizeof(x))){fprintf(stderr,"clamp mismatch cpu=%d mode=%d case=%d\n",caps,t%3,t);return 2;}
                    clamps++;
                }
            }
        }
    }
    for(int kind=0;kind<=5;kind++){
        uint8_t a[64],b[64],input[64],x[64],y[64];
        memset(a,0x4a,64);memset(b,0x4a,64);ff_init_scantable_permutation(a,kind);checked_permutation(b,kind);
        if(memcmp(a,b,64))return 3;
        for(int i=0;i<64;i++)input[i]=next()%64;
        ff_permute_scantable(x,input,a);checked_scan(y,input,b);
        if(memcmp(x,y,64))return 4;
    }
    printf("configurations=%d callbacks=%d clamped=%d scan_layouts=6\n",configs,calls,clamps);
    return 0;
}
