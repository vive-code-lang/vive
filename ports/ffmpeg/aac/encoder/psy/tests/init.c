/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "libavutil/mem.h"

typedef struct Allocation {
    int kind;
    size_t bytes;
} Allocation;
static struct {
    Allocation events[6];
    int fail, calls, count;
} alloc;
static void record(int kind, size_t size)
{
    av_assert0(alloc.count < 6);
    alloc.events[alloc.count++] = (Allocation){kind,size};
}
static void *model_alloc(size_t size)
{
    record(1,size);
    return ++alloc.calls == alloc.fail ? NULL : av_mallocz(size);
}
static void *channel_alloc(size_t count, size_t width)
{
    record(2,count * width);
    return ++alloc.calls == alloc.fail ? NULL : av_calloc(count,width);
}
static void release(void *field)
{
    void *ptr;
    memcpy(&ptr,field,sizeof(ptr));
    record(3,!!ptr);
    av_freep(field);
}
#define av_mallocz model_alloc
#define av_calloc channel_alloc
#define av_freep release
#include "stock_init.inc"
#include "init_adapter.h"

static unsigned completed, refusals, failed_alloc, scenarios;
static unsigned rng = 0x40a572b3;
static unsigned next(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    return rng ^= rng << 5;
}
static void setup(FFPsyContext *ctx, AVCodecContext *av, int rate, int64_t bitrate,
                  int channels, int cutoff, int quality, int vbr, int small)
{
    static uint8_t long_bands[]={4,4,4,4,8,8,8,8,12,16,24,48,64,160,192,200,160,200};
    static uint8_t short_bands[]={4,4,4,4,4,8,8,12,16,24,40};
    static uint8_t isolated[]={1,3,7,11};
    *ctx=(FFPsyContext){0};
    *av=(AVCodecContext){0};
    av->ch_layout.nb_channels=channels;
    av->bit_rate=bitrate;
    av->sample_rate=rate;
    av->global_quality=quality;
    av->flags=vbr ? AV_CODEC_FLAG_QSCALE : 0;
    ctx->avctx=av;
    ctx->cutoff=cutoff;
    static uint8_t *bands[2];
    static int sizes[2];
    ctx->bands=bands;
    ctx->num_bands=sizes;
    ctx->bands[0]=small ? isolated : long_bands;
    ctx->bands[1]=short_bands;
    ctx->num_bands[0]=small ? FF_ARRAY_ELEMS(isolated) : FF_ARRAY_ELEMS(long_bands);
    ctx->num_bands[1]=FF_ARRAY_ELEMS(short_bands);
    ctx->bitres.size=913;
}

static int scenario(int rate,int64_t bitrate,int channels,int cutoff,int quality,int vbr,int fail,int small)
{
    FFPsyContext a,b;
    AVCodecContext av,bv;
    setup(&a,&av,rate,bitrate,channels,cutoff,quality,vbr,small);
    setup(&b,&bv,rate,bitrate,channels,cutoff,quality,vbr,small);
    alloc.calls=alloc.count=0;alloc.fail=fail;
    int wanted=stock_init(&a);
    Allocation expected[6];
    int expected_count=alloc.count;
    memcpy(expected,alloc.events,expected_count*sizeof(*expected));
    alloc.calls=alloc.count=0;
    int got=psy_3gpp_init(&b);
    if (wanted!=got || expected_count!=alloc.count || memcmp(expected,alloc.events,expected_count*sizeof(*expected))
        || a.bitres.size!=b.bitres.size || !!a.model_priv_data!=!!b.model_priv_data)
        goto mismatch;
    if (a.model_priv_data) {
        AacPsyContext am=*(AacPsyContext *)a.model_priv_data,bm=*(AacPsyContext *)b.model_priv_data;
        if (!am.ch || !bm.ch || memcmp(am.ch,bm.ch,channels*sizeof(*am.ch)))
            goto mismatch;
        am.ch=bm.ch=NULL;
        if (memcmp(&am,&bm,sizeof(am))) {
            const uint8_t *x=(const void *)&am,*y=(const void *)&bm;
            for (size_t i=0;i<sizeof(am);i++)
                if (x[i]!=y[i]) {
                    size_t at=i & ~(size_t)3;
                    uint32_t old,value;
                    memcpy(&old,x+at,4);memcpy(&value,y+at,4);
                    fprintf(stderr,"model offset %zu (coefficients at %zu, width %zu): %08x/%08x\n",
                            at,offsetof(AacPsyContext,psy_coef),sizeof(AacPsyCoeffs),old,value);
                    break;
                }
            goto mismatch;
        }
    }
    alloc.count=0;stock_end(&a);
    memcpy(expected,alloc.events,alloc.count*sizeof(*expected));expected_count=alloc.count;
    alloc.count=0;psy_3gpp_end(&b);
    if (a.model_priv_data || b.model_priv_data || expected_count!=alloc.count
        || memcmp(expected,alloc.events,expected_count*sizeof(*expected)))
        goto mismatch;
    completed+=!got;refusals+=got==AVERROR(EINVAL);failed_alloc+=got==AVERROR(ENOMEM);scenarios++;
    return 0;
mismatch:
    fprintf(stderr,"rate=%d bitrate=%lld ch=%d cutoff=%d q=%d vbr=%d allocation=%d status=%d/%d res=%d/%d\n",
            rate,(long long)bitrate,channels,cutoff,quality,vbr,fail,wanted,got,a.bitres.size,b.bitres.size);
    return 1;
}

int main(void)
{
    static const int rates[]={7350,8000,11025,12000,16000,22050,24000,32000,44100,48000,64000,88200,96000};
    static const int kbps[]={0,1,21,22,23,59,60,71,72,87,88,103,104,128,256};
    for (unsigned i=0;i<640;i++) {
        int rate=rates[next()%FF_ARRAY_ELEMS(rates)],ch=1+next()%6;
        int64_t bitrate=i<FF_ARRAY_ELEMS(kbps) ? (int64_t)kbps[i]*1000*ch : (next()%512000);
        int cutoff=i%6==0 ? -(int)(1+next()%1000) : i%6==1 ? 1+next()%((rate/2)-1) : 0;
        int quality=i%7 ? (int)(1+next()%1000) : 0;
        if (scenario(rate,bitrate,ch,cutoff,quality,i&1,0,i%9==0)) return 1;
    }
    for (int fail=1;fail<=2;fail++)
        for (int i=0;i<6;i++)
            if (scenario(48000,128000,2,0,i*118,i&1,fail,i==0)) return 1;
    printf("%u matched model lifecycles: %u initialized coefficient tables and channel histories, "
           "%u refused cutoffs, %u allocation failures\n",scenarios,completed,refusals,failed_alloc);
}
