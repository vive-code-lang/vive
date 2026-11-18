/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive identical JPEG handler results through the original and checked packet
 * readers and compare the dispatch positions, warnings and moved frame. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mjpegdec.h"
#include "libavutil/intreadwrite.h"

typedef struct Observation {
    int calls, second, starts[16], stops[16], skips[16], kinds[16];
    int got, result, moved, picture, bottom, skip, restart, adobe, size, cursor;
    char logs[2048];
} Observation;

static Observation *obs;
static const uint8_t *data;

static int segment(MJpegDecodeContext *s,int id)
{
    GetByteContext *b=&s->gB;
    int op=bytestream2_peek_byte(b), i=obs->calls++;
    obs->kinds[i]=id;
    obs->starts[i]=b->buffer_start-data;
    obs->stops[i]=b->buffer_end-data;
    obs->skips[i]=s->mjpb_skiptosod;
    obs->second+=id==3 && b->buffer_start-data>=80;
    bytestream2_skip(b,(op&7)+1);
    if (id==3 && !(op&128)) s->got_picture=1;
    if (op&128) return AVERROR(EINVAL)-id;
    return 0;
}

static int quant(MJpegDecodeContext *s){return segment(s,1);}
static int huff(MJpegDecodeContext *s){return segment(s,2);}
static int sof(MJpegDecodeContext *s){return segment(s,3);}
static int sos(MJpegDecodeContext *s){return segment(s,4);}
#define ff_mjpeg_decode_dqt quant
#define ff_mjpeg_decode_dht huff
#define ff_mjpeg_decode_sof sof
#define ff_mjpeg_decode_sos sos
#include "libavcodec/mjpegbdec.c"
#define mjpegb_decode_frame checked_packet
#include "jpeg_b_adapter.h"
#undef mjpegb_decode_frame

static void capture(void *ctx,int level,const char *fmt,va_list args)
{
    if (!obs) return;
    size_t n=strlen(obs->logs);
    vsnprintf(obs->logs+n,sizeof(obs->logs)-n,fmt,args);
}

static Observation observe(const uint8_t *bytes,int n,int i,int checked)
{
    Observation result={.got=17};
    AVCodecContext av={0}; MJpegDecodeContext s={0};
    AVPacket packet={.data=(uint8_t *)bytes,.size=n};
    AVFrame *in=av_frame_alloc(), *out=av_frame_alloc();
    in->format=AV_PIX_FMT_GRAY8;in->height=1;in->width=7;in->buf[0]=av_buffer_alloc(7);
    s.picture_ptr=in;s.avctx=&av;av.priv_data=&s;
    av.skip_frame=i&1?AVDISCARD_ALL:AVDISCARD_DEFAULT;
    av.err_recognition=i&2?AV_EF_EXPLODE:0;av.debug=i&4?FF_DEBUG_QP:0;
    s.interlaced=!!(i&8);s.bottom_field=!!(i&16);s.interlace_polarity=!!(i&32);
    s.lossless=!!(i&64);s.qscale[0]=-(i%211);s.qscale[1]=i%19-12;s.qscale[2]=i%29-13;
    s.restart_interval=19;s.mjpb_skiptosod=27;s.got_picture=7;s.adobe_transform=13;
    obs=&result;data=bytes;
    result.result=checked?checked_packet(&av,out,&result.got,&packet):
                          mjpegb_decode_frame(&av,out,&result.got,&packet);
    result.cursor=s.gB.buffer?(int)(s.gB.buffer-bytes):-1;
    result.moved=!!out->buf[0] && out->width==7 && !in->buf[0];
    result.picture=s.got_picture; result.bottom=s.bottom_field; result.skip=s.mjpb_skiptosod;
    result.restart=s.restart_interval;result.adobe=s.adobe_transform;result.size=s.buf_size;
    obs=NULL; av_frame_free(&out);av_frame_free(&in);return result;
}

static unsigned seed=0x41505042;
static unsigned rand32(void){seed^=seed<<13;seed^=seed>>17;return seed^=seed<<5;}

static void header(uint8_t *p,int second,int model)
{
    AV_WB32(p+4,model%13?MKBETAG('m','j','p','g'):0);
    AV_WB32(p+8,model%5?40+rand32()%45:rand32()%4);AV_WB32(p+16,second);
    for(int j=1;j<6;j++){
        unsigned variant=rand32()%9;
        uint32_t offset=variant<6?40+5*j:variant==6?0:variant==7?255:rand32();
        AV_WB32(p+16+4*j,offset);
    }
}

int main(void)
{
    unsigned full=0, failed=0, moved=0, second=0, cut=0;
    av_log_set_callback(capture);
    for(int i=0;i<20000;i++) {
        uint8_t bytes[200+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        for(int j=0;j<160;j++)bytes[j]=rand32();
        header(bytes,i%3?80:0,i);header(bytes+80,0,i+1);
        int n=i%4?160:i%161;
        if(n<160){memset(bytes+n,0,sizeof(bytes)-n);cut++;}
        const uint8_t *src=!n && (i&4)?NULL:bytes;
        Observation x=observe(src,n,i,0),y=observe(src,n,i,1);
        if(memcmp(&x,&y,sizeof(x))){
            fprintf(stderr,"case=%d size=%d rc=%d/%d calls=%d/%d skip=%d/%d\nstock=%s\nvive=%s\n",
                    i,n,x.result,y.result,x.calls,y.calls,x.skip,y.skip,x.logs,y.logs);return 1;
        }
        full++;failed+=x.result<0;moved+=x.moved;second+=x.second;
    }
    printf("cases=%u refused=%u cuts=%u moved=%u second_sof=%u\n",full,failed,cut,moved,second);
    return 0;
}
