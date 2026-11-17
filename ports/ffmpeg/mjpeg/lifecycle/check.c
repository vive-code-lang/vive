/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the registered lifetime against the pinned source, including every
 * resource still owned after a failed allocation or VLC construction. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mjpegdec.h"
#include "libavcodec/vlc.h"
#include "libavutil/intreadwrite.h"

typedef struct History {
    int frames, tables, fail_frame, fail_table, refused;
    int used_checked;
    char logs[2048];
} History;

static History *active;
static int checked_build(VLC *, const uint8_t *, const uint8_t *, int, void *);

static AVFrame *alloc_frame(void)
{
    if (active && ++active->frames == active->fail_frame) {
        active->refused++;
        return NULL;
    }
    return av_frame_alloc();
}

static int make_vlc(VLC *v, const uint8_t *lengths, const uint8_t *values, int ac, void *logctx)
{
    if (active && ++active->tables == active->fail_table) {
        active->refused++;
        return AVERROR(EINVAL);
    }
    return active && active->used_checked ? checked_build(v, lengths, values, ac, logctx)
                                          : ff_mjpeg_build_vlc(v, lengths, values, ac, logctx);
}

#define av_frame_alloc alloc_frame
#define ff_mjpeg_build_vlc make_vlc
#include "libavcodec/mjpegdec.c"
#define init_default_huffman_tables checked_defaults
#define ff_mjpeg_decode_init checked_init
#define ff_mjpeg_decode_end checked_end
#define decode_flush checked_flush
#include "jpeg_life_tables.h"
#include "jpeg_life_init.h"
#include "jpeg_life_end.h"
#undef av_frame_alloc
#undef ff_mjpeg_build_vlc
#undef init_default_huffman_tables
#undef ff_mjpeg_decode_init
#undef ff_mjpeg_decode_end
#undef decode_flush
#define ff_mjpeg_build_vlc checked_build
#include "jpeg_life_vlc.h"
#undef ff_mjpeg_build_vlc

static void record(void *ctx, int level, const char *fmt, va_list args)
{
    if (active) {
        size_t n = strlen(active->logs);
        vsnprintf(active->logs + n, sizeof(active->logs) - n, fmt, args);
    }
}

typedef struct Fixture {
    AVCodecContext *ctx;
    AVCodec identity;
    AVFrame *borrowed;
    History h;
} Fixture;

/* Use a 256-symbol DHT so every byte of its published raw table belongs to
 * the stream, including when a later table fails and defaults are restored. */
static int metadata(uint8_t *p, int which)
{
    switch (which) {
    case 1: return 0;
    case 2: p[0]=0; p[1]=19; return 2;
    case 3: case 4:
        AV_WL32(p,44); AV_WL32(p+4,24); p[12]=which-2; return 13;
    case 5: AV_WL32(p,4); return 4;
    case 6: AV_WL32(p,0xffffffff); return 4;
    case 7: case 8: case 9: {
        int len=275+(which==9?17:0);
        AV_WB16(p,len); p[2]=which==7?0:0x10;
        p[10]=255; p[11]=1;
        for (int i=0;i<256;i++) p[19+i]=255-i;
        p[275]=0xf0;
        return len;
    }
    default: return 0;
    }
}

static void prepare(Fixture *f, int n, int which, int fault, int checked)
{
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    f->ctx=avcodec_alloc_context3(codec);
    MJpegDecodeContext *s=f->ctx->priv_data;
    f->identity=*codec;
    f->identity.id=n%7==0?AV_CODEC_ID_AMV:AV_CODEC_ID_MJPEG;
    f->ctx->codec=&f->identity;
    f->ctx->codec_id=n%3==0?AV_CODEC_ID_SMVJPEG:AV_CODEC_ID_MJPEG;
    f->ctx->codec_tag=n&1?MKTAG('M','J','P','G'):MKTAG('j','p','e','g');
    f->ctx->field_order=n%3==0?AV_FIELD_BB:n%3==1?AV_FIELD_UNKNOWN:AV_FIELD_TT;
    f->ctx->coded_height=19+n%35;
    s->extern_huff=(n/3)&1;
    s->interlace_polarity=(n/7)&1;
    s->smv_frames_per_jpeg=n%5-2;
    s->got_picture=7; s->first_picture=0; s->buffer_size=123;
    s->hwaccel_pix_fmt=AV_PIX_FMT_GRAY8;
    s->hwaccel_sw_pix_fmt=AV_PIX_FMT_YUV444P;
    if (n&2) s->picture_ptr=f->borrowed=av_frame_alloc();
    if (which) {
        f->ctx->extradata=av_mallocz(400+AV_INPUT_BUFFER_PADDING_SIZE);
        f->ctx->extradata_size=metadata(f->ctx->extradata,which);
    }
    memset(s->raw_huffman_lengths,0xa5,sizeof(s->raw_huffman_lengths));
    memset(s->raw_huffman_values,0x63,sizeof(s->raw_huffman_values));
    f->h=(History){.used_checked=checked, .fail_frame=fault<=2?fault:0,
                   .fail_table=fault>=3?fault-2:0};
}

static int same_vlc(const VLC *a,const VLC *b)
{
    return a->bits==b->bits && a->table_size==b->table_size &&
           a->table_allocated==b->table_allocated && !!a->table==!!b->table &&
           (!a->table || !memcmp(a->table,b->table,a->table_size*sizeof(*a->table)));
}

static int same(const Fixture *x, const Fixture *y)
{
    MJpegDecodeContext *a=x->ctx->priv_data, *b=y->ctx->priv_data;
#define EQ(f) if(a->f!=b->f) return 0
#define IMAGE(f) if(memcmp(a->f,b->f,sizeof(a->f))) return 0
#define PRESENT(f) if(!!a->f!=!!b->f) return 0
    EQ(first_picture); EQ(got_picture); EQ(orig_height); EQ(buffer_size); EQ(ljpeg_buffer_size);
    EQ(interlace_polarity); EQ(smv_frames_per_jpeg); EQ(smv_next_frame); EQ(flipped);
    EQ(hwaccel_pix_fmt); EQ(hwaccel_sw_pix_fmt); EQ(iccnum); EQ(iccread);
    PRESENT(avctx); PRESENT(picture); PRESENT(picture_ptr); PRESENT(smv_frame); PRESENT(buffer);
    PRESENT(ljpeg_buffer); PRESENT(stereo3d); PRESENT(hwaccel_picture_private); PRESENT(jls_state);
    PRESENT(iccentries); PRESENT(exif_metadata.entries); EQ(exif_metadata.count);
    if(a->smv_frame) { EQ(smv_frame->width); EQ(smv_frame->height); PRESENT(smv_frame->buf[0]); }
    if((a->picture_ptr==x->borrowed)!=(b->picture_ptr==y->borrowed) ||
       (a->picture==a->picture_ptr)!=(b->picture==b->picture_ptr)) return 0;
    if(x->ctx->chroma_sample_location!=y->ctx->chroma_sample_location ||
       x->ctx->colorspace!=y->ctx->colorspace ||
       (a->gB.buffer ? bytestream2_tell(&a->gB) : -1)!=(b->gB.buffer ? bytestream2_tell(&b->gB) : -1)) return 0;
    IMAGE(raw_huffman_lengths); IMAGE(raw_huffman_values); IMAGE(permutated_scantable);
    for(int i=0;i<3;i++) for(int j=0;j<4;j++) if(!same_vlc(&a->vlcs[i][j],&b->vlcs[i][j])) return 0;
    for(int i=0;i<MAX_COMPONENTS;i++){PRESENT(blocks[i]);PRESENT(last_nnz[i]);}
    return x->h.frames==y->h.frames && x->h.tables==y->h.tables &&
           x->h.refused==y->h.refused && !strcmp(x->h.logs,y->h.logs);
}

static void add_resources(Fixture *f,int n)
{
    MJpegDecodeContext *s=f->ctx->priv_data;
    s->buffer=av_malloc(19); s->ljpeg_buffer=av_malloc(22); s->ljpeg_buffer_size=11;
    s->stereo3d=av_stereo3d_alloc(); s->hwaccel_picture_private=av_malloc(17); s->jls_state=av_malloc(31);
    s->iccentries=av_calloc(2,sizeof(*s->iccentries));s->iccnum=2;s->iccread=1;
    s->iccentries[1].data=av_malloc(9);s->iccentries[1].length=9;
    for (int i=0;i<4;i++) {s->blocks[i]=av_malloc(17+i);s->last_nnz[i]=av_malloc(5+i);}
    s->interlaced=n&1; s->bottom_field=(n/3)&1; f->ctx->frame_num=(n/5)&1;
    s->got_picture=1; s->smv_next_frame=4;
    if (s->smv_frame) {s->smv_frame->buf[0]=av_buffer_alloc(12);s->smv_frame->width=12;s->smv_frame->height=1;}
}

static void finish(Fixture *f)
{
    av_frame_free(&f->borrowed);
    f->ctx->codec=avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    avcodec_free_context(&f->ctx);
}

/* Generate prefix trees with varying depth, incomplete trees and deliberately
 * oversubscribed histograms. Compare the actual lookup tables if accepted. */
static unsigned random_state=0x4a504547;
static unsigned next(void)
{
    random_state^=random_state<<13; random_state^=random_state>>17;
    return random_state^=random_state<<5;
}

static int compare_vlc(int n)
{
    uint8_t counts[17]={0}, values[256];
    uint8_t symbols[512], lengths[256]; uint64_t written;
    int available=2, total=0;
    for (int d=1; d<=16; d++) {
        int limit=FFMIN(255,FFMIN(available,256-total));
        int used=next()%(limit+1);
        if (d<3 && n%3) used=0;
        counts[d]=used;total+=used;available=(available-used)*2;
    }
    if (n%9==0 && total<254) {total+=3-counts[1];counts[1]=3;}
    for(int i=0;i<total;i++) values[i]=i%19?next():0;
    int ac=n&1;
    if(!vive_mjpeg_life_code_lengths(counts,17,lengths,256,&written) || written!=total) return 1;
    for(int big=0;big<=1;big++) {
        if(!vive_mjpeg_life_vlc_symbols(values,total,symbols,2*total,ac,big)) return 2;
        for(int i=0;i<total;i++) {
            int v=!ac?values[i]:values[i]?values[i]+16:4096;
            if((big?AV_RB16(symbols+2*i):AV_RL16(symbols+2*i))!=v) return 3;
        }
    }
    VLC a={0}, b={0};
    int x=ff_mjpeg_build_vlc(&a,counts,values,ac,NULL),y=checked_build(&b,counts,values,ac,NULL);
    int ok=x==y && (x<0 || same_vlc(&a,&b));
    ff_vlc_free(&a);ff_vlc_free(&b);
    return ok?0:4;
}

int main(void)
{
    int opens=0, refused=0, allocations=0, fallbacks=0, smv=0, blanks=0, retried=0;
    av_log_set_callback(record);
    for(int n=0;n<4096;n++) if(compare_vlc(n)) return 5;
    for(int n=0;n<80;n++) for(int which=0;which<10;which++) for(int fault=0;fault<16;fault++){
        Fixture f[2]={0}; int rc[2];
        for(int c=0;c<2;c++) {
            prepare(&f[c],n,which,fault,c);active=&f[c].h;
            rc[c]=c?checked_init(f[c].ctx):ff_mjpeg_decode_init(f[c].ctx);active=NULL;
        }
        if(rc[0]!=rc[1] || !same(f,f+1)) {
            fprintf(stderr,"init n=%d extra=%d fault=%d rc=%d/%d vlc=%d/%d\n",n,which,fault,rc[0],rc[1],f[0].h.tables,f[1].h.tables);return 1;
        }
        opens++; refused+=rc[0]<0;allocations+=f[0].h.refused;fallbacks+=!!strstr(f[0].h.logs,"switching back");
        smv+=!!((MJpegDecodeContext*)f[0].ctx->priv_data)->smv_frame;
        for(int c=0;c<2;c++){add_resources(&f[c],n);active=&f[c].h;if(n&2){if(c)checked_flush(f[c].ctx);else decode_flush(f[c].ctx);}active=NULL;}
        if(!same(f,f+1)) return 2;
        for(int k=0;k<2;k++) {
            for(int c=0;c<2;c++){active=&f[c].h;rc[c]=c?checked_end(f[c].ctx):ff_mjpeg_decode_end(f[c].ctx);active=NULL;}
            if(rc[0]!=rc[1] || !same(f,f+1)) return 3;
            retried+=k;
        }
        finish(f);finish(f+1);
    }
    for(int c=0;c<2;c++){
        Fixture f={0};prepare(&f,0,0,0,c);
        if(c?checked_end(f.ctx):ff_mjpeg_decode_end(f.ctx)) return 4;
        finish(&f);blanks++;
    }
    printf("vlc_histograms=4096 opens=%d refused=%d injected_failures=%d external_fallbacks=%d smv_frames=%d repeated_close=%d blank_close=%d\n",
           opens,refused,allocations,fallbacks,smv,retried,blanks);
    return 0;
}
