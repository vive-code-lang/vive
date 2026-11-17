/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise real AVCodecContext format negotiation and frame buffers on both
 * sides, retaining decoder state when the next frame marker is malformed. */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
typedef struct TrialAlloc { unsigned count, fail_at; size_t bytes[8]; } TrialAlloc;
static TrialAlloc *allocation_probe;
static int refuse_private;
static void *trial_calloc(size_t count, size_t size)
{
    if (allocation_probe && allocation_probe->count < 8) {
        allocation_probe->bytes[allocation_probe->count++] = count * size;
        if (allocation_probe->count == allocation_probe->fail_at) return NULL;
    }
    return av_calloc(count,size);
}
static void *trial_zero(size_t size)
{
    return refuse_private ? NULL : av_mallocz(size);
}
#define av_calloc trial_calloc
#define av_mallocz trial_zero
#include "libavcodec/mjpegdec.c"
#define ff_mjpeg_decode_sof checked_sof
#include "sof_adapter.h"
#undef ff_mjpeg_decode_sof
#undef av_calloc
#undef av_mallocz

typedef struct Events {
    int fail_format, fail_buffer, formats, buffers, last_format, last_flag;
} Events;
static char diagnostics[8192];
static unsigned seed = 0x534f4630;
static unsigned sample(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}
static void record(void *ctx, int level, const char *fmt, va_list args)
{
    size_t end = strlen(diagnostics);
    if (level <= AV_LOG_DEBUG && end < sizeof(diagnostics) - 10) {
        int n = snprintf(diagnostics + end, sizeof(diagnostics) - end, "%d ", level);
        vsnprintf(diagnostics + end + n, sizeof(diagnostics) - end - n, fmt, args);
    }
}
static enum AVPixelFormat choose(AVCodecContext *c, const enum AVPixelFormat *choices)
{
    Events *e = c->opaque;
    e->formats++;
    if (e->fail_format) return AV_PIX_FMT_NONE;
    for (; *choices != AV_PIX_FMT_NONE; choices++)
        if (!(av_pix_fmt_desc_get(*choices)->flags & AV_PIX_FMT_FLAG_HWACCEL)) return *choices;
    return AV_PIX_FMT_NONE;
}
static int buffer(AVCodecContext *c, AVFrame *frame, int flags)
{
    Events *e = c->opaque;
    e->buffers++; e->last_format = frame->format; e->last_flag = flags;
    if (e->fail_buffer) return AVERROR(ENOMEM);
    return avcodec_default_get_buffer2(c, frame, flags);
}

static AVCodecContext *open_codec(Events *events)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MJPEG);
    AVCodecContext *s = avcodec_alloc_context3(codec);
    s->opaque = events; s->thread_count = 1; s->get_format = choose; s->get_buffer2 = buffer;
    if (avcodec_open2(s, codec, NULL) < 0) return NULL;
    return s;
}

static const char *difference(MJpegDecodeContext *a, MJpegDecodeContext *b)
{
#define SCALAR(f) if (a->f != b->f) return #f
#define ARRAY(f) if (memcmp(a->f, b->f, sizeof(a->f))) return #f
    SCALAR(width); SCALAR(height); SCALAR(bits); SCALAR(cur_scan); SCALAR(h_max); SCALAR(v_max);
    SCALAR(nb_components); SCALAR(adobe_transform); SCALAR(rct); SCALAR(rgb); SCALAR(interlaced);
    SCALAR(bottom_field); SCALAR(got_picture); SCALAR(first_picture);
    SCALAR(hwaccel_pix_fmt); SCALAR(hwaccel_sw_pix_fmt); SCALAR(pix_desc);
    SCALAR(avctx->bits_per_raw_sample); SCALAR(avctx->width); SCALAR(avctx->height);
    SCALAR(avctx->coded_width); SCALAR(avctx->coded_height); SCALAR(avctx->pix_fmt);
    SCALAR(avctx->color_range); SCALAR(avctx->sw_pix_fmt);
    SCALAR(picture_ptr->flags); SCALAR(picture_ptr->pict_type); SCALAR(picture_ptr->width);
    SCALAR(picture_ptr->height); SCALAR(picture_ptr->format);
    ARRAY(permutated_scantable); ARRAY(component_id); ARRAY(quant_index);
    ARRAY(h_count); ARRAY(v_count); ARRAY(upscale_h); ARRAY(upscale_v); ARRAY(linesize);
    ARRAY(block_stride); ARRAY(coefs_finished); ARRAY(picture_ptr->linesize);
    for (int i = 0; i < 4; i++) {
        if (!!a->blocks[i] != !!b->blocks[i] || !!a->last_nnz[i] != !!b->last_nnz[i]) return "block ownership";
        if (a->blocks[i] && (*a->blocks[i])[0] != (*b->blocks[i])[0]) return "block reset";
        if (a->last_nnz[i] && a->last_nnz[i][0] != b->last_nnz[i][0]) return "run reset";
    }
    if (a->picture_ptr->format == AV_PIX_FMT_PAL8 && a->picture_ptr->data[1] && b->picture_ptr->data[1] &&
        memcmp(a->picture_ptr->data[1], b->picture_ptr->data[1], AVPALETTE_SIZE)) return "palette";
    return NULL;
#undef ARRAY
#undef SCALAR
}

static int hw_ret, hw_calls;
static int start_hw(AVCodecContext *ctx, const AVBufferRef *ref, const uint8_t *buf, uint32_t size)
{
    MJpegDecodeContext *s = ctx->priv_data;
    if (ref || buf != s->raw_image_buffer || size != s->raw_image_buffer_size ||
        !s->hwaccel_picture_private || ((const uint8_t *)s->hwaccel_picture_private)[31]) return AVERROR_BUG;
    ++hw_calls;
    return hw_ret;
}

static int hardware(MJpegDecodeContext *a, MJpegDecodeContext *b)
{
    static const FFHWAccel hw = {.start_frame=start_hw, .frame_priv_data_size=32};
    uint8_t data[11+AV_INPUT_BUFFER_PADDING_SIZE]={0,11,8,0,16,0,13,1,1,0x11,0};
    for (int t=0;t<4;t++) {
        int returns[2];
        for (int arm=0;arm<2;arm++) {
            MJpegDecodeContext *s=arm ? b : a;
            s->width=13; s->height=16; s->bits=8; s->nb_components=1; s->rgb=0;
            s->avctx->bits_per_raw_sample=8;
            s->pegasus_rct=s->bayer=s->ls=s->progressive=s->lossless=0;
            s->interlaced=s->bottom_field=s->got_picture=1; s->interlace_polarity=0;
            s->buf_size=0; s->avctx->codec_id=AV_CODEC_ID_MJPEG; s->avctx->pix_fmt=AV_PIX_FMT_GRAY8;
            memset(s->h_count,0,sizeof(s->h_count)); memset(s->v_count,0,sizeof(s->v_count));
            s->h_count[0]=s->v_count[0]=1;
            s->avctx->hwaccel=&hw.p; s->raw_image_buffer=data; s->raw_image_buffer_size=11;
            bytestream2_init(&s->gB,data,11); hw_ret=(int[]){0,AVERROR(EIO),7,0}[t];
            refuse_private=t==3; hw_calls=0;
            returns[arm]=arm ? checked_sof(s) : ff_mjpeg_decode_sof(s);
            if (hw_calls!=(t!=3)) return 1;
            refuse_private=0; s->avctx->hwaccel=NULL; av_freep(&s->hwaccel_picture_private);
        }
        int expected=t==3 ? AVERROR(ENOMEM) : hw_ret < 0 ? hw_ret : 0;
        if (returns[0]!=expected || returns[1]!=expected) return 1;
    }
    return 0;
}

int main(void)
{
    static const uint32_t layouts[] = {
        0x11110000,0x11111100,0x11111111,0x11412100,0x22111122,0x22111111,
        0x12121100,0x22122100,0x21211100,0x21112100,0x22211200,0x22221100,0x22112200,0x11222200,
        0x11000000,0x13000000,0x14000000,0x31000000,0x33000000,0x34000000,0x41000000,0x43000000,0x44000000,
        0x12111100,0x14121200,0x14111100,0x22211100,0x22112100,0x21111100,0x11311100,
        0x31111100,0x22121100,0x22111200,0x41211100,0x22111100,0x23111100,0x42111100,
        0x24111100,0x41111100,0x22222222,0x22222200,0x22220000,0x22000000,
        0x44444400,0x17131300,0x10111100,0x11011100
    };
    static const int depths[] = {1,7,8,9,10,12,16,8}; 
    unsigned accepted = 0, refused = 0, negotiations = 0, allocations = 0, failed_buffers = 0, failed_formats = 0;
    Events e[2] = {0};
    unsigned progressive_allocations=0, partial_failures=0;
    av_log_set_callback(record); av_log_set_level(AV_LOG_DEBUG);
    AVCodecContext *ca = open_codec(e), *cb = open_codec(e+1);
    if (!ca || !cb) return 1;
    MJpegDecodeContext *a = ca->priv_data, *b = cb->priv_data;
    for (int t = 0; t < 24000; t++) {
        uint8_t data[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        int n = 0;
        uint32_t shape = layouts[t % FF_ARRAY_ELEMS(layouts)];
        for (int i = 0; i < 4; i++) if ((shape >> (24 - 8 * i)) & 255) n++;
        int depth = depths[sample() % FF_ARRAY_ELEMS(depths)];
        int w = (t % 9 == 0 ? 16 : 5 + sample() % 61), h = (t % 9 == 0 ? 16 : 5 + sample() % 53);
        int len = 8 + n*3, available = len;
        AV_WB16(data, len); data[2] = depth; AV_WB16(data + 3,h); AV_WB16(data + 5,w); data[7] = n;
        const char *ids = t % 3 == 0 ? "RGBX" : t % 3 == 1 ? "CMYK" : "1234";
        for (int i = 0; i < n; i++) {
            data[8 + 3*i] = ids[i]; data[9 + 3*i] = shape >> (24 - 8*i); data[10 + 3*i] = i;
        }
        if (t % 17 == 0) {
            switch (sample() % 8) {
            case 0: data[2] = 17; break;
            case 1: data[7] = 5; break;
            case 2: data[10 + 3*(n-1)] = 4; break;
            case 3: available = sample() % len; break;
            case 4: AV_WB16(data,6); break;
            case 5: data[9 + 3*(n-1)] = 0; break;
            case 6: AV_WB16(data+5,0); break;
            case 7: data[7] = 0; break;
            }
        }
#define BOTH(f,x) a->f = b->f = (x)
        BOTH(ls, t % 9 == 0); BOTH(progressive, t % 5 == 0); BOTH(lossless, a->ls || t % 7 == 0);
        BOTH(bayer, t % 29 == 0); BOTH(pegasus_rct, t % 37 == 0); BOTH(orig_height, t % 4 ? 0 : 2*h);
        BOTH(force_pal8,t % 21 == 0); BOTH(palette_index,t % 13 == 0); BOTH(adobe_transform,(int)(sample()%4)-1);
        BOTH(cs_itu601,t & 1); BOTH(multiscope, sample() % 3); BOTH(interlace_polarity, t % 5 == 0);
        BOTH(smv_frames_per_jpeg, 1 + sample()%8); BOTH(cur_scan,17); BOTH(buf_size,t % 19 ? 0 : 1);
        if (t % 11 == 0) { BOTH(first_picture,1); }
        if (t % 13 == 0) { BOTH(interlaced,1); BOTH(bottom_field,!a->interlace_polarity); BOTH(got_picture,1); }
        BOTH(avctx->lowres, t % 8 == 0 ? sample()%4 : 0);
        BOTH(avctx->pkt_timebase.num,1); BOTH(avctx->pkt_timebase.den,t % 3 ? 30 : 15);
        BOTH(avctx->codec_tag,t%4 == 0 ? MKTAG('A','V','D','J') : t%4 == 1 ? MKTAG('A','V','R','n') : 0);
        BOTH(avctx->codec_id,t%11 == 0 ? AV_CODEC_ID_SMVJPEG : AV_CODEC_ID_MJPEG);
        BOTH(avctx->skip_frame,t%3 == 0 ? AVDISCARD_DEFAULT : AVDISCARD_ALL);
        for (int i = 0; i < 4; i++) {
            if (a->blocks[i] && b->blocks[i]) (*a->blocks[i])[0] = (*b->blocks[i])[0] = 613;
            if (a->last_nnz[i] && b->last_nnz[i]) *a->last_nnz[i] = *b->last_nnz[i] = 43;
            a->coefs_finished[i] = b->coefs_finished[i] = UINT64_C(0x1234fedc) ^ t;
        }
        memset(e,0,sizeof(e)); e[0].fail_buffer=e[1].fail_buffer=(t%23==0); e[0].fail_format=e[1].fail_format=(t%31==0);
        bytestream2_init(&a->gB,data,available); b->gB=a->gB;
        TrialAlloc requests[2] = {0};
        requests[0].fail_at=requests[1].fail_at=(t%7==0 ? 1+sample()%8 : 0);
        allocation_probe=requests;
        diagnostics[0]=0;
        int x=ff_mjpeg_decode_sof(a); char expected[sizeof(diagnostics)]; strcpy(expected,diagnostics);
        allocation_probe=requests+1;
        diagnostics[0]=0; int y=checked_sof(b);
        allocation_probe=NULL;
        if (memcmp(requests,requests+1,sizeof(*requests))) return 1;
        progressive_allocations+=requests[0].count;
        partial_failures+=requests[0].fail_at && requests[0].count>=requests[0].fail_at;
        const char *change=difference(a,b);
        if (x!=y || bytestream2_tell(&a->gB)!=bytestream2_tell(&b->gB) || memcmp(e,e+1,sizeof(*e)) ||
            change || strcmp(expected,diagnostics)) {
            fprintf(stderr,"trial %d, shape %08x, depth %d, components %d, flags los:%d prog:%d ls:%d; "
                    "stock %d/%d vs checked %d/%d; state %s\nstock log %s\nchecked log %s\n",
                    t,shape,depth,n,a->lossless,a->progressive,a->ls,x,bytestream2_tell(&a->gB),
                    y,bytestream2_tell(&b->gB),change?change:"equal",expected,diagnostics);
            return 1;
        }
        if (x<0) refused++; else accepted++;
        negotiations+=e[0].formats; allocations+=e[0].buffers;
        failed_formats+=e[0].formats && e[0].fail_format;
        failed_buffers+=e[0].buffers && e[0].fail_buffer;
#undef BOTH
    }
    if (hardware(a,b)) return 1;
    printf("%u progressive allocations (%u partial refusals), four hardware callback controls\n",
           progressive_allocations,partial_failures);
    ca->codec_id = cb->codec_id = AV_CODEC_ID_MJPEG;
    avcodec_free_context(&ca); avcodec_free_context(&cb);
    printf("%u accepted, %u refused, %u negotiations (%u refused), %u buffer requests (%u refused)\n",
           accepted,refused,negotiations,failed_formats,allocations,failed_buffers);
    return 0;
}
