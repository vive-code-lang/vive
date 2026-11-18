/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define ff_aac_psy_model reference_aac_psy_model
#define psy_3gpp_analyze reference_analyze
#include "libavcodec/aacpsy.c"
#undef psy_3gpp_analyze
#undef ff_aac_psy_model
#include "analysis_adapter.h"
#include <stdio.h>
#include <string.h>

typedef struct Model {
    FFPsyContext ctx; AVCodecContext av; FFPsyChannel output[2]; FFPsyChannelGroup group;
    int counts[2]; uint8_t rows[2][64], *bands[2];
} Model;

static uint32_t rng = 0x79a542d1;
static uint32_t next(void) { rng ^= rng<<13; rng ^= rng>>17; return rng ^= rng<<5; }
static void setup(Model *s, int n, int rate, int abr, int quality, int mode, int cutoff)
{
    memset(s,0,sizeof(*s));
    s->ctx.avctx=&s->av; s->ctx.ch=s->output; s->ctx.group=&s->group; s->ctx.num_groups=1;
    s->ctx.bands=s->bands; s->ctx.num_bands=s->counts; s->ctx.num_lens=2; s->ctx.cutoff=cutoff;
    s->group.num_ch=n; s->av.ch_layout.nb_channels=n; s->av.sample_rate=rate;
    s->av.bit_rate=abr*n; s->av.global_quality=quality; s->av.flags=mode?AV_CODEC_FLAG_QSCALE:0;
    for (int j=0;j<2;j++) {
        s->counts[j]=j ? 12 : 40; s->bands[j]=s->rows[j]; int size=j ? 128 : 1024;
        for (int i=0;i<s->counts[j];i++) s->rows[j][i]=size/s->counts[j]+(i<size%s->counts[j]);
    }
    av_assert0(!psy_3gpp_init(&s->ctx));
}

static int verify(Model *a,Model *b,int frame,int profile)
{
    AacPsyContext *pa=a->ctx.model_priv_data,*pb=b->ctx.model_priv_data;
    for (int ch=0;ch<a->group.num_ch;ch++) {
        if (memcmp(&pa->ch[ch],&pb->ch[ch],sizeof(*pa->ch))) {
            const uint32_t *av=(const void *)pa->ch[ch].band,*bv=(const void *)pb->ch[ch].band;
            for (unsigned i=0;i<sizeof(pa->ch[ch].band)/4;i++)
                if (av[i]!=bv[i]) {
                    unsigned slots=sizeof(AacPsyBand)/4;
                    fprintf(stderr,"profile %d frame %d ch %d band %u field %u stock=%08x checked=%08x\n",
                            profile,frame,ch,i/slots,i%slots,av[i],bv[i]); break;
                }
            return 1;
        }
    }
    if (memcmp(pa->psy_coef,pb->psy_coef,sizeof(pa->psy_coef)) || memcmp(&pa->pe,&pb->pe,sizeof(pa->pe)) ||
        pa->fill_level!=pb->fill_level || memcmp(&a->ctx.bitres,&b->ctx.bitres,sizeof(a->ctx.bitres)) ||
        memcmp(a->output,b->output,sizeof(a->output))) {
        fprintf(stderr,"profile %d frame %d differs in coefficients, reservoir or public bands (allocation %d/%d)\n",
                profile,frame,a->ctx.bitres.alloc,b->ctx.bitres.alloc); return 1;
    }
    return 0;
}

int main(void)
{
    Model a,b; unsigned frames=0,analyzed=0;
    float spectra[2][1024]; const float *input[2]={spectra[0],spectra[1]}; FFPsyWindowInfo wi[2]={{0}};
    for (int profile=0;profile<24;profile++) {
        unsigned n=1+(profile&1),rate=profile%3==0?24000:profile%3==1?44100:48000;
        int abr=profile%4==0?18000:profile%4==1?32000:64000,quality=(profile%5)*100;
        setup(&a,n,rate,abr,quality,profile%3==2,profile%4==0?8000:0);
        setup(&b,n,rate,abr,quality,profile%3==2,profile%4==0?8000:0);
        for (int frame=0;frame<45;frame++) {
            a.ctx.bitres.bits=b.ctx.bitres.bits=frame?next()%(2*((AacPsyContext *)a.ctx.model_priv_data)->frame_bits+1):0;
            for (unsigned ch=0;ch<n;ch++) {
                wi[ch].window_type[1]=wi[ch].window_type[0]; wi[ch].window_type[0]=(frame+ch)%4;
                wi[ch].num_windows=wi[ch].window_type[0]==EIGHT_SHORT_SEQUENCE?8:1;
                for (int i=0;i<1024;i++) {
                    float v=(int)(next()%32767)-16383;
                    if(frame%7==0) v=0; else if(frame%7==1) v=i%113==0?3000:0;
                    else if(frame%7==2) v*=0.001953125f; else if(frame%7==3) v=i%13?v*0.00000095f:v;
                    spectra[ch][i]=v;
                }
            }
            reference_analyze(&a.ctx,0,input,wi); psy_3gpp_analyze(&b.ctx,0,input,wi);
            if(verify(&a,&b,frame,profile)) return 1;
            frames++; analyzed+=n;
        }
        psy_3gpp_end(&a.ctx); psy_3gpp_end(&b.ctx);
    }
    printf("%u frame histories and %u channels matched thresholds, entropy, reservoir, public bands and retained state\n",frames,analyzed);
}
