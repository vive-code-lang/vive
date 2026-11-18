/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the complete cursor and metadata across repeated registered markers.
 * Refuse the same FFmpeg-owned allocation on each side. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/stereo3d.h"
#include "libavcodec/exif.h"
#include "libavcodec/mjpegdec.h"

typedef struct Events {
    unsigned fail, calls, exif, rejected;
    size_t sizes[4];
    int cursor[4], kinds[4];
} Events;
static Events *observed;
static MJpegDecodeContext *active;
static char logs[4096];
static int allocation(int kind, size_t size)
{
    if (!observed || observed->calls==4) return 1;
    unsigned i=observed->calls++;
    observed->kinds[i]=kind; observed->sizes[i]=size;
    observed->cursor[i]=bytestream2_tell(&active->gB);
    if (observed->calls==observed->fail) {
        observed->rejected++;
        return 0;
    }
    return 1;
}
static void *marker_alloc(size_t n) { return allocation(1,n) ? av_malloc(n) : NULL; }
static void *marker_array(size_t n, size_t v) { return allocation(2,n*v) ? av_calloc(n,v) : NULL; }
static AVStereo3D *marker_stereo(void) { return allocation(3,sizeof(AVStereo3D)) ? av_stereo3d_alloc() : NULL; }
static int marker_tiff(void *ctx, const uint8_t *data, size_t n, AVExifMetadata *meta,
                       enum AVExifHeaderMode mode)
{
    if (observed) observed->exif++;
    return av_exif_parse_buffer(ctx,data,n,meta,mode);
}
#define av_malloc marker_alloc
#define av_calloc marker_array
#define av_stereo3d_alloc marker_stereo
#define av_exif_parse_buffer marker_tiff
#include "libavcodec/mjpegdec.c"
#define parse_avid checked_avid
#define mjpeg_decode_app checked_app
#define mjpeg_decode_com checked_com
#include "jpeg_avid_adapter.h"
#include "jpeg_meta_adapter.h"
#undef parse_avid
#undef mjpeg_decode_app
#undef mjpeg_decode_com
#undef av_malloc
#undef av_calloc
#undef av_stereo3d_alloc
#undef av_exif_parse_buffer

static void record(void *ctx, int level, const char *fmt, va_list args)
{
    size_t n=strlen(logs);
    if (!observed || n+30>=sizeof(logs)) return;
    int k=snprintf(logs+n,sizeof(logs)-n,"[%d:%d]",bytestream2_tell(&active->gB),level);
    vsnprintf(logs+n+k,sizeof(logs)-n-k,fmt,args);
}

static unsigned seed=0x41505043;
static unsigned sample(void)
{
    seed^=seed<<13; seed^=seed>>17; return seed^=seed<<5;
}

static int payload(int kind, int step, uint8_t *p, int *tag)
{
    static const uint8_t exif[]={'E','x','i','f',0,0,'I','I',42,0,8,0,0,0,1,0,
                                  0x12,1,3,0,1,0,0,0,6,0,0,0,0,0,0,0};
    static const char *const notes[]={"CS=ITU601","MULTISCOPE II","Metasoft MJPEG Codec",
        "Intel(R) JPEG Library, version 1.5","AVID","unrecognized"};
    *tag=APP0+sample()%16;
    for (int i=0;i<100;i++) p[i]=sample();
    switch (kind) {
    case 0: memcpy(p,"AVI1",4); return 4+sample()%14;
    case 1: memcpy(p,"JFIF",4); p[12]=1; p[13]=2; return 4+sample()%65;
    case 2: memcpy(p,"Adobe",5); p[11]=sample()%4; return 4+sample()%23;
    case 3: memcpy(p,"Adobe_CM",8); return 24;
    case 4: memcpy(p,"LJIF",4); p[12]=sample()%5; return 4+sample()%19;
    case 5: memcpy(p,step&1?"rloc":"colr",4); return 4+sample()%6;
    case 6: memcpy(p,step&1?"mrfx":"xfrm",4); return 4+sample()%6;
    case 7: *tag=APP3; memcpy(p,"_JPSJPS_",8); p[12]=sample()%5; p[13]=sample()%3; return 8+sample()%13;
    case 8: *tag=APP1; memcpy(p,exif,sizeof(exif)); return sizeof(exif);
    case 9: *tag=APP1; memcpy(p,exif,sizeof(exif)); p[6]=sample(); return 6+sample()%30;
    case 10: *tag=APP1; memcpy(p+4,"mjpg",4); return 4+sample()%60;
    case 11: case 12: case 13: case 14: case 15:
        *tag=APP2; memcpy(p,"ICC_PROFILE",11); p[11]=0;
        p[12]=1+step%3; p[13]=3;
        if (kind==12) p[9]='X';
        if (kind==13) p[12]=sample()%6;
        if (kind==14) p[13]=sample()%6;
        return kind==15 ? 14 : 4+sample()%60;
    case 16: case 17: case 18: case 19: case 20: case 21: {
        const char *s=notes[kind-16]; int n=strlen(s); *tag=COM; memcpy(p,s,n);
        switch(step%5) {
        case 0: return n;
        case 1: p[n]='\n'; return n+1;
        case 2: p[n]=0; return n+11;
        case 3: return n-1;
        default: if (kind==20) { p[12]=1+sample()%2; return 13; } return n+4;
        }
    }
    case 22: *tag=COM; return sample()%3;
    case 23: *tag=-1; p[12]=step%4; return sample()%24;
    default: return sample()%55;
    }
}

static int same(MJpegDecodeContext *a, MJpegDecodeContext *b)
{
#define FIELD(x) if(a->x!=b->x) return 0
    FIELD(colr); FIELD(xfrm); FIELD(adobe_transform); FIELD(rgb); FIELD(pegasus_rct);
    FIELD(interlace_polarity); FIELD(cs_itu601); FIELD(flipped); FIELD(multiscope);
    FIELD(avctx->sample_aspect_ratio.num); FIELD(avctx->sample_aspect_ratio.den);
    FIELD(iccnum); FIELD(iccread); FIELD(exif_metadata.count);
    if (!!a->iccentries!=!!b->iccentries || !!a->stereo3d!=!!b->stereo3d ||
        !!a->exif_metadata.entries!=!!b->exif_metadata.entries) return 0;
    if (a->stereo3d) {FIELD(stereo3d->type);FIELD(stereo3d->flags);FIELD(stereo3d->view);}
    for (int i=0;i<a->iccnum;i++) {
        FIELD(iccentries[i].length);
        if (!!a->iccentries[i].data!=!!b->iccentries[i].data) return 0;
        if (a->iccentries[i].data &&
            memcmp(a->iccentries[i].data,b->iccentries[i].data,a->iccentries[i].length)) return 0;
    }
    for (unsigned i=0;i<a->exif_metadata.count;i++) {
        const AVExifEntry *x=&a->exif_metadata.entries[i],*y=&b->exif_metadata.entries[i];
        if (x->id!=y->id || x->type!=y->type || x->count!=y->count) return 0;
        if (x->id==0x112 && *x->value.uint!=*y->value.uint) return 0;
    }
#undef FIELD
    return 1;
}

int main(void)
{
    MJpegDecodeContext *s[]={av_mallocz(sizeof(MJpegDecodeContext)),av_mallocz(sizeof(MJpegDecodeContext))};
    unsigned accepted=0, refused=0, failed=0, tiffs=0, chunks=0, early=0;
    for(int j=0;j<2;j++) s[j]->avctx=avcodec_alloc_context3(NULL);
    av_log_set_callback(record); av_log_set_level(AV_LOG_DEBUG);
    for(int t=0;t<18000;t++) {
        uint8_t data[144+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        int kind=t%25, tag;
        int n=payload(kind,t/25,data+2,&tag), size=n+2;
        AV_WB16(data,size);
        if(t%29==0) size=sample()%(size+1);
        Events e[2]={0}; e[0].fail=e[1].fail=(t%9==0 ? 1+sample()%2 : 0);
        unsigned options=sample();
        for(int j=0;j<2;j++) {
            if(t%47==0) {reset_icc_profile(s[j]); av_exif_free(&s[j]->exif_metadata);}
            s[j]->avctx->debug=(options&1?FF_DEBUG_STARTCODE:0)|(options&2?FF_DEBUG_PICT_INFO:0);
            s[j]->avctx->err_recognition=options&4?AV_EF_EXPLODE:0;
            s[j]->avctx->codec_tag=(options>>3)&1; s[j]->got_picture=(options>>4)&1; s[j]->bayer=(options>>5)&1;
            bytestream2_init(&s[j]->gB,data,size);
        }
        int returns[2]; char expected[sizeof(logs)];
        for(int j=0;j<2;j++) {
            observed=&e[j]; active=s[j]; logs[0]=0;
            if(tag<0) {
                if(j) checked_avid(active,data+2,n); else parse_avid(active,data+2,n);
                returns[j]=0;
            } else if(tag==COM) {
                returns[j]=j?checked_com(active):mjpeg_decode_com(active);
            } else {
                returns[j]=j?checked_app(active,tag):mjpeg_decode_app(active,tag);
            }
            if(!j) strcpy(expected,logs);
            observed=NULL;
        }
        if(returns[0]!=returns[1] || bytestream2_tell(&s[0]->gB)!=bytestream2_tell(&s[1]->gB) ||
           memcmp(e,e+1,sizeof(*e)) || strcmp(expected,logs) || !same(s[0],s[1])) {
            fprintf(stderr,"trial %d, kind %d, marker %d, available %d, stock %d/%d, checked %d/%d\n%s\n%s\n",
                    t,kind,tag,size,returns[0],bytestream2_tell(&s[0]->gB),returns[1],bytestream2_tell(&s[1]->gB),expected,logs);
            return 1;
        }
        if(returns[0]<0) refused++; else accepted++;
        failed+=e[0].rejected; tiffs+=e[0].exif; chunks+=kind>=11&&kind<=15&&e[0].calls>0;
        early+=kind==1&&returns[0]==0&&bytestream2_tell(&s[0]->gB)<size;
    }
    for(int j=0;j<2;j++) {
        av_exif_free(&s[j]->exif_metadata); reset_icc_profile(s[j]); av_freep(&s[j]->stereo3d);
        avcodec_free_context(&s[j]->avctx); av_free(s[j]);
    }
    printf("%u accepted, %u refused, %u allocation refusals, %u EXIF parser calls, %u ICC allocation paths, %u thumbnail cursors before marker end\n",
           accepted,refused,failed,tiffs,chunks,early);
    return 0;
}
