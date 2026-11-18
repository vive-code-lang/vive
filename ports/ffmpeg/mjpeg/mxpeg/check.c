/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run successive key and delta packets through both registered controllers.
 * The shared JPEG handlers inject controlled SOF, SOS, DQT and DHT outcomes. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mjpegdec.h"
#include "libavcodec/decode.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct History {
    unsigned fail, operations, refused, masks, refs, buffers, scans;
    int fault_kind;
    char log[2048];
} History;
static History *active;

static int admit(int kind)
{
    if (!active || kind!=active->fault_kind) return 1;
    if (++active->operations==active->fail) {active->refused++;return 0;}
    return 1;
}
static void *mask_alloc(size_t n){if(active)active->masks++;return admit(1)?av_malloc(n):NULL;}
static void *mask_zero(size_t n){if(active)active->masks++;return admit(1)?av_mallocz(n):NULL;}
static AVFrame *new_frame(void){return admit(2)?av_frame_alloc():NULL;}
static int frame_ref(AVFrame *dst,const AVFrame *src)
{
    if(active) active->refs++;
    return admit(3)?av_frame_ref(dst,src):AVERROR(ENOMEM);
}
static int picture_buffer(AVCodecContext *ctx,AVFrame *frame,int flags)
{
    MJpegDecodeContext *s=ctx->priv_data;
    if(active) active->buffers++;
    if(!admit(4)) return AVERROR(ENOMEM);
    frame->format=AV_PIX_FMT_GRAY8;frame->width=s->width;frame->height=s->height;
    int rc=av_frame_get_buffer(frame,32);
    if(rc>=0)memset(frame->data[0],0x5b,frame->linesize[0]*frame->height);
    return rc;
}
static int quant(MJpegDecodeContext *s){return bytestream2_get_byte(&s->gB)&1?AVERROR(EIO):0;}
static int huff(MJpegDecodeContext *s){return bytestream2_get_byte(&s->gB)&1?AVERROR(EINVAL):0;}
static int sof(MJpegDecodeContext *s)
{
    unsigned op=bytestream2_get_byte(&s->gB);
    unsigned w=bytestream2_get_byte(&s->gB), h=bytestream2_get_byte(&s->gB);
    if((op&1)||!w||!h) return AVERROR_INVALIDDATA;
    s->interlaced=!!(op&2);s->first_picture=0;s->width=w;s->height=h;
    av_frame_unref(s->picture_ptr);
    int rc=picture_buffer(s->avctx,s->picture_ptr,AV_GET_BUFFER_FLAG_REF);
    if(rc<0)return rc;
    s->got_picture=1;return 0;
}
static int sos(MJpegDecodeContext *s)
{
    unsigned op=bytestream2_get_byte(&s->gB);
    if(active)active->scans++;
    return op&1?AVERROR(EIO):0;
}

#define av_malloc mask_alloc
#define av_mallocz mask_zero
#define av_frame_alloc new_frame
#define av_frame_ref frame_ref
#define ff_get_buffer picture_buffer
#define ff_mjpeg_decode_dqt quant
#define ff_mjpeg_decode_dht huff
#define ff_mjpeg_decode_sof sof
#define ff_mjpeg_decode_sos sos
#include "libavcodec/mxpegdec.c"
#define mxpeg_decode_init checked_init
#define mxpeg_decode_end checked_end
#define mxpeg_decode_frame checked_packet
#include "mxpeg_adapter.h"
#undef mxpeg_decode_init
#undef mxpeg_decode_end
#undef mxpeg_decode_frame
#undef av_malloc
#undef av_mallocz
#undef av_frame_alloc
#undef av_frame_ref

static void capture(void *ctx,int level,const char *fmt,va_list args)
{
    if(!active)return;
    size_t n=strlen(active->log);
    vsnprintf(active->log+n,sizeof(active->log)-n,fmt,args);
}

static int build_packet(uint8_t *b,int history,int step)
{
    int at=0,variant=(history+step)%17;
#define B(y) b[at++]=(y)
#define MARK(y) do{B(255);B(y);}while(0)
    MARK(SOI);
    if(variant==1 || variant==2){
        MARK(APP0);B(0);B(4);B(33);B(44);
        MARK(variant==1?DHT:DQT);B(step%2);
    }
    if(step==0 || variant%5==0){
        MARK(SOF0);B(variant==5?2:variant==10?1:0);B(variant==15?64:32);B(16);
    }
    if(variant==3 || variant==6){MARK(SOF0);B(0);B(32);B(16);MARK(SOF0);B(0);B(32);B(16);}
    if(variant!=4 && variant!=10 && variant!=11){
        unsigned cols=variant==8?65535:variant==9?32:variant==12?3:2;
        unsigned rows=variant==8?65535:1;
        MARK(COM);B(0);B(variant==13?5:variant==14?240:variant==9?18:15);
        B('M');B('X');B('M');B(0);AV_WL16(b+at,cols);at+=2;AV_WL16(b+at,rows);at+=2;
        B(0);B(0);B(0);B(0);B(step%3==2?0xff:step%3==1?0xf0:0x0f);
        if(variant==9){B(0x10);B(0x80);B(0x30);}
    }
    if(variant!=16){MARK(SOS);B(variant==7?1:0);}
    if(variant==11){MARK(SOI);B(88);}
    if(variant!=3){MARK(EOI);}
    if(variant==16)at=history%at;
    return at;
}

static int equal_frame(const AVFrame *a,const AVFrame *b)
{
    if (!!a!=!!b) return 0;
    if (!a) return 1;
    return a->width==b->width && a->height==b->height && a->format==b->format &&
           a->flags==b->flags && a->pict_type==b->pict_type && !!a->data[0]==!!b->data[0] &&
           a->linesize[0]==b->linesize[0];
}

typedef struct Side {
    AVCodecContext *ctx;
    AVFrame *out;
    History history;
    int status,got;
} Side;

static int equal(Side *a,Side *b)
{
    MXpegDecodeContext *x=a->ctx->priv_data,*y=b->ctx->priv_data;
#define F(n) if(x->n!=y->n)return 0
#define P(n) if(!!x->n!=!!y->n)return 0
    F(picture_index);F(got_sof_data);F(got_mxm_bitmask);F(bitmask_size);F(has_complete_frame);
    F(mb_width);F(mb_height);F(jpg.got_picture);F(jpg.first_picture);F(jpg.interlaced);
    F(jpg.mb_bitmask_size);F(jpg.width);F(jpg.height);P(jpg.reference);P(jpg.mb_bitmask);
    P(mxm_bitmask);P(completion_bitmask);
    for (int i=0;i<2;i++) if(!equal_frame(x->picture[i],y->picture[i]) ||
        (x->jpg.picture_ptr==x->picture[i])!=(y->jpg.picture_ptr==y->picture[i]) ||
        (x->jpg.reference==x->picture[i])!=(y->jpg.reference==y->picture[i])) return 0;
    if(x->jpg.gB.buffer!=y->jpg.gB.buffer || x->jpg.gB.buffer_start!=y->jpg.gB.buffer_start) return 0;
    if(x->bitmask_size && (memcmp(x->mxm_bitmask,y->mxm_bitmask,x->bitmask_size) ||
                             memcmp(x->completion_bitmask,y->completion_bitmask,x->bitmask_size)))return 0;
    return a->status==b->status && a->got==b->got && equal_frame(a->out,b->out) &&
           !memcmp(&a->history,&b->history,sizeof(a->history));
}

int main(void)
{
    unsigned packets=0,failed=0,output=0,refused=0,masks=0,refs=0,scans=0,opens=0;
    av_log_set_callback(capture);
    for(int n=0;n<640;n++) {
        Side s[2]={0};uint8_t bytes[256+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        for(int c=0;c<2;c++) {
            s[c].ctx=avcodec_alloc_context3(&ff_mxpeg_decoder.p);s[c].out=av_frame_alloc();
            s[c].history=(History){.fail=1+(unsigned)n%7,.fault_kind=n%6};
            active=&s[c].history;s[c].status=c?checked_init(s[c].ctx):mxpeg_decode_init(s[c].ctx);
            active=NULL;
        }
        if(!equal(s,s+1))return 1;
        opens++;
        if(s[0].status>=0)for(int step=0;step<13;step++) {
            int len=build_packet(bytes,n,step);memset(bytes+len,0,sizeof(bytes)-len);
            AVPacket packet={.data=bytes,.size=len};
            for(int c=0;c<2;c++){
                Side *side=s+c;av_frame_unref(side->out);side->got=0;
                side->ctx->err_recognition=n%2?AV_EF_EXPLODE:0;
                side->ctx->skip_frame=n%23==0&&step==4?AVDISCARD_ALL:AVDISCARD_DEFAULT;
                active=&side->history;active->log[0]=0;
                side->status=c?checked_packet(side->ctx,side->out,&side->got,&packet):
                               mxpeg_decode_frame(side->ctx,side->out,&side->got,&packet);
                active=NULL;
            }
            if(!equal(s,s+1)){fprintf(stderr,"history=%d packet=%d rc=%d/%d output=%d/%d\nstock: %s\nvive: %s\n",
                    n,step,s[0].status,s[1].status,s[0].got,s[1].got,s[0].history.log,s[1].history.log);return 2;}
            packets++;failed+=s[0].status<0;output+=s[0].got;
        }
        for(int c=0;c<2;c++){active=&s[c].history;s[c].status=c?checked_end(s[c].ctx):mxpeg_decode_end(s[c].ctx);active=NULL;}
        if(!equal(s,s+1)) return 3;
        for(int c=0;c<2;c++){av_frame_free(&s[c].out);avcodec_free_context(&s[c].ctx);}
        refused+=s[0].history.refused;masks+=s[0].history.masks;refs+=s[0].history.refs;scans+=s[0].history.scans;
    }
    printf("opens=%u packets=%u refused=%u outputs=%u faults=%u mask_allocs=%u references=%u scans=%u\n",
           opens,packets,failed,output,refused,masks,refs,scans);
    return 0;
}
