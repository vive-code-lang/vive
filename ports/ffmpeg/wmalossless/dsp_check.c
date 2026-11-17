/* Compare persistent predictor coefficients and history with the pinned decoder. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include "libavutil/cpu.h"
#include WMALL_SOURCE

static uint32_t rng;
static uint32_t next_word(void)
{
    rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
    return rng;
}
static void emit(const void *p, size_t size)
{
    if (fwrite(p,1,size,stdout) != size) exit(2);
}

static void multi(WmallDecodeCtx *s, int channels, int order, int depth, int count)
{
    int taps = channels * order;
    s->num_channels = channels;
    s->bits_per_sample = depth;
    s->mclms_order = order;
    s->mclms_scaling = (order + channels) & 15;
    s->mclms_recent = taps;
    for (int i=0; i<taps * channels; ++i) s->mclms_coeffs[i] = next_word();
    for (int i=0; i<channels * channels; ++i) s->mclms_coeffs_cur[i] = next_word();
    for (int i=0; i<2*taps; ++i) {
        s->mclms_prevvalues[i] = next_word();
        s->mclms_updates[i] = (int)(next_word()%3) - 1;
    }
    for (int i=0; i<channels; ++i) {
        s->is_channel_coded[i] = (i+order)%3 != 1;
        for (int j=0; j<count; ++j) s->channel_residues[i][j] = next_word();
    }
    revert_mclms(s,count);
    emit(s->mclms_coeffs,2*taps*channels);
    emit(s->mclms_coeffs_cur,2*channels*channels);
    emit(s->mclms_prevvalues,8*taps);
    emit(s->mclms_updates,8*taps);
    emit(&s->mclms_recent,sizeof(s->mclms_recent));
    for (int i=0;i<channels;++i) emit(s->channel_residues[i],count*sizeof(int32_t));
}

static void cascade_case(WmallDecodeCtx *s, int order, int depth, int version, int recent)
{
    s->bits_per_sample = depth;
    s->num_channels = 1;
    s->bV3RTM = version;
    s->cdlms_ttl[0] = 2;
    s->update_speed[0] = 8;
    for (int stage=0; stage<2; ++stage) {
        s->cdlms[0][stage].order = order;
        s->cdlms[0][stage].recent = recent;
        s->cdlms[0][stage].scaling = (order / 8 + stage) % 16;
        memset(s->cdlms[0][stage].coefs,0,sizeof(s->cdlms[0][stage].coefs));
        for (int i=0; i<order; ++i) s->cdlms[0][stage].coefs[i] = next_word();
        for (int i=0; i<2*order; ++i) {
            s->cdlms[0][stage].lms_updates[i] = (int)(next_word()%33)-16;
            s->cdlms[0][stage].lms_prevvalues[i] = next_word();
        }
    }
    for (int i=0;i<65;++i) s->channel_residues[0][i] = next_word();
    for (int round=0; round<2; ++round) {
#if defined(CONFIG_LIBVIVE_WMA_LOSSLESS) && CONFIG_LIBVIVE_WMA_LOSSLESS
        wmall_change_speed(s,0,!round);
        wmall_cascade(s,0,round?3:0,round?65:3,depth == 24);
#else
        if (round) use_normal_update_speed(s,0);
        else use_high_update_speed(s,0);
        if (depth == 16) revert_cdlms16(s,0,round?3:0,round?65:3);
        else             revert_cdlms32(s,0,round?3:0,round?65:3);
#endif
    }
    emit(s->channel_residues[0],65*sizeof(int));
    for (int stage=0;stage<2;++stage) {
        emit(s->cdlms[0][stage].coefs,sizeof(s->cdlms[0][stage].coefs));
        emit(s->cdlms[0][stage].lms_prevvalues,sizeof(s->cdlms[0][stage].lms_prevvalues));
        emit(s->cdlms[0][stage].lms_updates,sizeof(s->cdlms[0][stage].lms_updates));
        emit(&s->cdlms[0][stage].recent,sizeof(int));
    }
}

int main(int argc, char **argv)
{
    if (argc != 2) return 3;
    av_force_cpu_flags(atoi(argv[1]));
    WmallDecodeCtx *s = av_mallocz(sizeof(*s));
    if (!s) return 4;
    ff_llauddsp_init(&s->dsp);
    rng = 0x51af34;
    const int orders[] = { 8,16,24,80,248,256 };
    for (int depth=16;depth<=24;depth+=8) {
        for (int channels=1;channels<=8;++channels)
            for (int order=2;order<=32;order+=2) multi(s,channels,order,depth,67);
        for (int k=0;k<6;++k)
            for (int version=0;version<=1;++version)
                for (int wrap=0;wrap<=1;++wrap)
                    cascade_case(s,orders[k],depth,version,wrap?0:orders[k]);
    }
    for (int n=1;n<=21;++n) {
        s->num_channels=2; s->acfilter_order=16; s->acfilter_scaling=n%16;
        for (int i=0;i<16;++i) s->acfilter_coeffs[i]=next_word();
        for (int ch=0;ch<2;++ch) {
            for (int i=0;i<16;++i) s->acfilter_prevvalues[ch][i]=next_word();
            for (int i=0;i<32;++i) s->channel_residues[ch][i]=next_word();
        }
        revert_acfilter(s,n);
        revert_inter_ch_decorr(s,n);
        emit(s->acfilter_prevvalues,2*16*sizeof(int));
        for (int ch=0;ch<2;++ch) emit(s->channel_residues[ch],32*sizeof(int));
    }
    av_free(s);
    return 0;
}
