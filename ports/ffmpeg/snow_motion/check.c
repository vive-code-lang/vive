/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/snow.h"
#include "libavutil/avassert.h"
#define ff_snow_inner_add_yblock stock_blend
#define ff_snow_pred_block stock_predict
#include "originals.h"
#undef ff_snow_inner_add_yblock
#undef ff_snow_pred_block
#include "snow_motion_adapter.h"

static unsigned rng = 3614291;
static unsigned random_word(void) { rng = 1664525 * rng + 1013904223; return rng >> 8; }
static void noise(uint8_t *p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = random_word(); }
static const int dimensions[][2] = {{1,1},{2,4},{4,2},{3,7},{8,8},{16,16},{32,32},{19,9}};

static unsigned fractions(void)
{
    uint8_t src[48*40], a[48*32], b[sizeof(a)];
    const int8_t filters[][4] = {{0},{0},{42,-14,5,-1},{57,-26,4,-3},{-127,103,-63,125}};
    unsigned count = 0;
    noise(src, sizeof(src));
    for (unsigned shape = 0; shape < FF_ARRAY_ELEMS(dimensions); shape++) {
        int w = dimensions[shape][0], h = dimensions[shape][1];
        for (int sign = -1; sign <= 1; sign += 2) {
            int stride = sign*(w+13), sr = sign < 0 ? (h+6)*-stride : 0;
            int dr = sign < 0 ? (h-1)*-stride : 0;
            for (unsigned k = 0; k < FF_ARRAY_ELEMS(filters); k++) {
                Plane p = {.fast_mc = k < 2, .diag_mc = !(k & 1)};
                memcpy(p.hcoeff, filters[k], sizeof(p.hcoeff));
                for (int y = 0; y < 16; y++) for (int x = 0; x < 16; x++) {
                    noise(a,sizeof(a)); memcpy(b,a,sizeof(a));
                    mc_block(&p, a+dr, src+sr, stride, w,h,x,y);
                    ff_vive_snow_mc(&p, b+dr, src+sr, stride, w,h,x,y);
                    av_assert0(!memcmp(a,b,sizeof(a))); count++;
                }
            }
        }
    }
    return count;
}

/* The encoder reuses one allocation for source edge pixels and destination.
 * Exercise that layout and overlapping live samples, preserving row order. */
static unsigned shared_fractions(void)
{
    uint8_t a[64*24], b[sizeof(a)];
    unsigned count = 0;
    for (int stride = -64; stride <= 64; stride += 128) {
        int at = (stride > 0 ? 4 : 16)*64+8;
        int targets[] = {at+32, at-2, at+3*stride+3, at+stride+7};
        for (unsigned i=0; i<FF_ARRAY_ELEMS(targets); i++) {
            Plane p = {.fast_mc=i&1, .diag_mc=(i>>1)&1, .hcoeff={42,-14,5,-1}};
            for (int phase=0; phase<256; phase++) {
                noise(a,sizeof(a)); memcpy(b,a,sizeof(a));
                mc_block(&p,a+targets[i],a+at,stride,4,4,phase&15,phase>>4);
                ff_vive_snow_mc(&p,b+targets[i],b+at,stride,4,4,phase&15,phase>>4);
                av_assert0(!memcmp(a,b,sizeof(a))); count++;
            }
        }
    }
    return count;
}

static unsigned prediction(void)
{
    enum { pitch=128 };
    uint8_t reference[pitch*128], a[pitch*32], b[sizeof(a)], ta[pitch*48], tb[sizeof(ta)];
    AVFrame frame = {0};
    SnowContext *s = calloc(1,sizeof(*s));
    ff_videodsp_init(&s->vdsp,8); init_qpel(s);
    noise(reference,sizeof(reference));
    s->last_picture[0] = &frame;
    for (unsigned i = 0; i < 3; i++) frame.data[i] = reference+32*pitch+32;
    for (unsigned k = 0; k < 3200; k++) {
        int plane = k%3, shape=k%FF_ARRAY_ELEMS(dimensions), w=dimensions[shape][0], h=dimensions[shape][1];
        int x=(int)(random_word()%80)-8, y=(int)(random_word()%80)-8;
        BlockNode block = {.mx=(int)(random_word()%33)-16,.my=(int)(random_word()%33)-16};
        s->chroma_h_shift=s->chroma_v_shift=k%3;
        s->mv_scale=1+(k%9);
        s->plane[plane].fast_mc=(k/3)%2; s->plane[plane].diag_mc=k&1;
        memcpy(s->plane[plane].hcoeff,(int8_t[]){42,-14,5,-1},4);
        if (k%7==0) { block.type=BLOCK_INTRA; block.color[plane]=random_word(); }
        noise(a,sizeof(a)); memcpy(b,a,sizeof(a));
        noise(ta,sizeof(ta)); memcpy(tb,ta,sizeof(ta));
        stock_predict(s,a,ta,pitch,x,y,w,h,&block,plane,64,64);
        ff_vive_snow_predict(s,b,tb,pitch,x,y,w,h,&block,plane,64,64);
        av_assert0(!memcmp(a,b,sizeof(a)) && !memcmp(ta,tb,sizeof(ta)));
    }
    free(s);
    return 3200;
}

static unsigned overlap(void)
{
    enum { W=32, H=32, pitch=44 };
    uint8_t weights[64*64], source[4][pitch*H], a[pitch*H], b[sizeof(a)];
    uint8_t *blocks[4];
    int16_t ra[H+2][pitch], rb[H+2][pitch], *la[H+2], *lb[H+2];
    slice_buffer sa={.line=la}, sb={.line=lb};
    for (int i=0; i<H+2; i++) { la[i]=ra[i]; lb[i]=rb[i]; }
    for (int k=0; k<1200; k++) {
        int width=1+(random_word()%W), h=1+(random_word()%H), os=2*FFMAX(width,h);
        int st=(k&1) ? pitch : -pitch, at=st<0 ? (h-1)*pitch : 0;
        int add=(k>>1)&1, x=random_word()%6, y=k%3;
        noise(weights,sizeof(weights)); noise((uint8_t *)source,sizeof(source));
        noise((uint8_t *)ra,sizeof(ra)); memcpy(rb,ra,sizeof(ra));
        noise(a,sizeof(a)); memcpy(b,a,sizeof(a));
        for (int j=0; j<4; j++) blocks[j]=source[j]+at;
        stock_blend(weights,os,blocks,width,h,x,y,st,&sa,add,add?a+at:NULL);
        ff_vive_snow_add(weights,os,blocks,width,h,x,y,st,&sb,add,add?b+at:NULL);
        av_assert0(!memcmp(a,b,sizeof(a)) && !memcmp(ra,rb,sizeof(ra)));
    }
    return 1200;
}

int main(void)
{
    unsigned a=fractions(), d=shared_fractions(), b=prediction(), c=overlap();
    printf("%u fractional filters, %u shared-plane filters, %u complete predictions, %u overlap blocks matched FFmpeg\n",a,d,b,c);
}
