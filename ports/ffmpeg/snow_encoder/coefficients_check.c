/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavcodec/snowenc.c"
#define encode_subband checked_subband
#define quantize checked_quantize
#define dequantize checked_dequantize
#define correlate checked_correlate
#define decorrelate checked_decorrelate
#define calculate_visual_weight checked_visual
#include "coefficients_adapter.h"
#undef encode_subband
#undef quantize
#undef dequantize
#undef correlate
#undef decorrelate
#undef calculate_visual_weight

static unsigned rng = 3314929U;
static unsigned word(void) { return rng = rng * 1664525U + 1013904223U; }
static SnowContext s[2];

static int bands(void)
{
    static const int qlogs[] = {-128,-100,-1,0,7,31,32,55,151,224,511,600};
    enum { N = 640 };
    IDWTELEM x[2][N], before[N];
    DWTELEM source[N];
    SubBand b = {0};
    for (int t=0; t<384; t++) {
        b.width = 1+word()%35; b.height = 1+word()%13;
        int stride = b.width+2+word()%7;
        b.qlog = (int)(word()%99)-51;
        s[0].qlog = qlogs[t % FF_ARRAY_ELEMS(qlogs)];
        s[0].qbias = (int)(word()%18)-6;
        for (int i=0; i<N; i++) {
            source[i] = (int)(word()&0x7ffff)-0x40000;
            before[i] = word(); x[0][i] = x[1][i] = 0x55aa;
        }
        quantize(&s[0], &b, x[0], source, stride, t&1);
        checked_quantize(&s[0], &b, x[1], source, stride, t&1);
        if (memcmp(x[0],x[1],sizeof(before))) return fprintf(stderr,"quantize %d\n",t),1;
        for (int median=0; median<2; median++) {
            memcpy(x[0],before,sizeof(before)); memcpy(x[1],before,sizeof(before));
            decorrelate(&s[0],&b,x[0],stride,0,median); checked_decorrelate(&s[0],&b,x[1],stride,0,median);
            if (memcmp(x[0],x[1],sizeof(before))) return fprintf(stderr,"decorrelate %d\n",t),1;
            correlate(&s[0],&b,x[0],stride,1,median); checked_correlate(&s[0],&b,x[1],stride,1,median);
            if (memcmp(x[0],before,sizeof(before)) || memcmp(x[1],before,sizeof(before)))
                return fprintf(stderr,"correlate %d\n",t),1;
        }
        dequantize(&s[0],&b,x[0],stride); checked_dequantize(&s[0],&b,x[1],stride);
        if (memcmp(x[0],x[1],sizeof(before))) return fprintf(stderr,"dequantize %d\n",t),1;
    }
    return 0;
}

static int codes(int *failed, int *partial)
{
    enum { N=512, CAP=8192 };
    uint8_t wire[2][CAP];
    IDWTELEM src[N], upper[N];
    int runs[2][N+1];
    for (int t=0; t<256; t++) {
        int w=1+word()%24, h=1+word()%12, stride=w+3;
        int density=t%5, usable=t%8==0 ? 39*w : t%8==1 ? 40*w+8 : CAP;
        SubBand parent={.width=w/2,.height=h/2};
        SubBand b[2]={{.width=w,.height=h,.parent=&parent},{.width=w,.height=h,.parent=&parent}};
        int rc[2], bytes[2];
        for (int i=0; i<N; i++) {
            src[i] = density && word()%10 < (unsigned)density ? word() : 0;
            upper[i] = word()%12 ? 0 : word();
        }
        for (int i=0; i<2; i++) {
            memset(runs[i],0x63,sizeof(runs[i])); s[i].run_buffer=runs[i];
            memset(wire[i],0xc5,CAP); memset(b[i].state,128,sizeof(b[i].state));
            ff_init_range_encoder(&s[i].c,wire[i],usable);
            ff_build_rac_states(&s[i].c,(1LL<<32)/20,248);
            rc[i]=(i ? checked_subband:encode_subband)(&s[i],&b[i],src,t&1 ? upper : NULL,stride,t&3);
            bytes[i]=ff_rac_terminate(&s[i].c,0);
        }
        *failed += rc[0] != 0;
        *partial += rc[0] != 0 && bytes[0] > 8;
        if (rc[0]!=rc[1] || bytes[0]!=bytes[1] || memcmp(wire[0],wire[1],CAP) ||
            memcmp(b[0].state,b[1].state,sizeof(b[0].state)) || memcmp(runs[0],runs[1],sizeof(runs[0])))
            return fprintf(stderr,"coefficient codes %d: size %d %d, return %d %d\n",t,bytes[0],bytes[1],rc[0],rc[1]),1;
    }
    return 0;
}

static int weights(void)
{
    enum { W=48,H=45 };
    IDWTELEM pixels[2][W*H], temp[2][W+16];
    for (int wavelet=0; wavelet<2; wavelet++)
        for (int levels=1; levels<=4; levels++) {
            for (int i=0; i<2; i++) {
                Plane *p=&s[i].plane[0];
                p->width=W; p->height=H;
                s[i].spatial_idwt_buffer=pixels[i]; s[i].temp_idwt_buffer=temp[i];
                s[i].spatial_decomposition_type=wavelet; s[i].spatial_decomposition_count=levels;
                for (int l=0; l<levels; l++)
                    for (int o=0; o<4; o++) {
                        int step=1<<(levels-l);
                        SubBand *b=&p->band[l][o];
                        b->width=W/step; b->height=H/step; b->stride=W*step;
                        b->ibuf=pixels[i]+((o&1) ? (W+1)/2:0)+(o>1 ? W*step/2:0);
                        b->qlog=-713;
                    }
                (i ? checked_visual:calculate_visual_weight)(&s[i],p);
            }
            for (int l=0; l<levels; l++)
                for (int o=0; o<4; o++)
                    if (s[0].plane[0].band[l][o].qlog!=s[1].plane[0].band[l][o].qlog)
                        return fprintf(stderr,"weight %d %d %d %d\n",wavelet,levels,l,o),1;
            if (memcmp(pixels[0],pixels[1],sizeof(pixels[0]))) return 1;
        }
    return 0;
}

int main(void)
{
    int refusals=0, partial=0;
    av_log_set_level(AV_LOG_QUIET);
    if (bands() || codes(&refusals,&partial) || weights() || !partial) return 1;
    printf("384 quantizer pairs, 768 correlation round trips, 256 sparse bands (%d output refusals including %d after partial output), 8 visual weighting planes matched\n",refusals,partial);
    return 0;
}
