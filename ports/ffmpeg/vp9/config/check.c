/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config_components.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/vpcc.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/put_bits.h"
#include "libavutil/mem.h"
#include "libavutil/pixfmt.h"
#if CONFIG_VP9_VIDEOTOOLBOX_HWACCEL
#include "libavcodec/vt_internal.h"
#include "libavcodec/vp9shared.h"
#endif

static void observe(unsigned i)
{
    static const enum AVPixelFormat formats[] = {AV_PIX_FMT_NONE, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P10,
        AV_PIX_FMT_YUV420P12, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P12,
        AV_PIX_FMT_RGB24, AV_PIX_FMT_YUV410P, AV_PIX_FMT_GRAY8, AV_PIX_FMT_PAL8};
    static const int sizes[][2] = {{0,0},{192,192},{320,240},{640,360},{1280,720},{1920,1080},
        {3840,2160},{8192,4320},{8192,4321},{2048,1088},{4096,2176}};
    const int *dims = sizes[i%FF_ARRAY_ELEMS(sizes)];
    AVCodecParameters p = {0};
    p.width=dims[0]; p.height=dims[1]; p.level=i%4 ? AV_LEVEL_UNKNOWN : 32;
    p.profile=i%5 ? AV_PROFILE_UNKNOWN : (int)(i%4);
    p.format=formats[(i/6)%FF_ARRAY_ELEMS(formats)];
    p.chroma_location=(i/2)%7;
    p.color_range=i%3; p.color_primaries=i%11; p.color_trc=i%12; p.color_space=i%9;
    AVRational fps={(i%7==0?-1:1)*(int)(i%12345), (int)(i%97)};
    uint8_t data[16+AV_INPUT_BUFFER_PADDING_SIZE]={0};
    PutBitContext pb;
    init_put_bits(&pb,data,16);
    unsigned actual=i%4, shown=i%11==0, inter=i%5==0, visible=i%3==0;
    put_bits(&pb,2,i%31 ? 2 : 0);
    put_bits(&pb,1,actual&1); put_bits(&pb,1,actual>>1);
    if (actual==3) put_bits(&pb,1,i%9==0);
    put_bits(&pb,1,shown);
    if (!shown) {
        put_bits(&pb,1,inter); put_bits(&pb,1,visible); put_bits(&pb,1,0);
        if (inter && !visible) put_bits(&pb,1,i%3!=0);
        put_bits(&pb,24,i%23 ? 0x498342 : 17);
        put_bits(&pb,1,i%2);
    }
    unsigned len=(put_bits_count(&pb)+7)/8;
    flush_put_bits(&pb);
    if (i%7==0) len%=3;
    memset(data+len,0,AV_INPUT_BUFFER_PADDING_SIZE);
    VPCC feature={-7,-7,-7,-7,-7};
    int ret=ff_isom_get_vpcc_features(NULL,&p,data,len,i%9 ? &fps : NULL,&feature);
    printf("%d %d %d %d %d %d\n",ret,feature.profile,feature.level,feature.bitdepth,feature.chroma_subsampling,
           feature.full_range_flag);
    AVIOContext *io=NULL;
    if (avio_open_dyn_buf(&io)<0) exit(1);
    ret=ff_isom_write_vpcc(NULL,io,data,len,&p);
    uint8_t *record;
    int count=avio_close_dyn_buf(io,&record);
    printf("%d %d\n",ret,count);
    if (count) fwrite(record,1,count,stdout);
    av_free(record);
#if CONFIG_VP9_VIDEOTOOLBOX_HWACCEL
    VP9SharedContext h={0};
    AVCodecContext c={0};
    c.priv_data=&h; c.sw_pix_fmt=p.format; c.chroma_sample_location=p.chroma_location;
    c.color_range=p.color_range; c.color_primaries=p.color_primaries; c.color_trc=p.color_trc;
    c.colorspace=p.color_space; c.level=p.level; h.h.profile=actual; h.h.bpp=8+2*(i%3);
    CFDataRef atom=ff_videotoolbox_vpcc_extradata_create(&c);
    printf("apple %d\n",!!atom);
    if (atom) { fwrite(CFDataGetBytePtr(atom),1,CFDataGetLength(atom),stdout); CFRelease(atom); }
#endif
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i=0; i<16384; ++i) observe(i);
    return ferror(stdout)!=0;
}
