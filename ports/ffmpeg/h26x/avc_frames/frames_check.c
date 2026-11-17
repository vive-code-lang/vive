/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#define alloc_scratch_buffers stock_scratch
#define release_unused_pictures stock_release
#define color_frame stock_color
#define h264_frame_start stock_start
#include "libavcodec/h264_slice.c"
#undef alloc_scratch_buffers
#undef release_unused_pictures
#undef color_frame
#undef h264_frame_start
#include <avc_frames_adapter.h>
#include <stdio.h>

static void check_scratch(void)
{
    static H264Context h;
    for (unsigned k = 0; k < 128; k++) {
        H264SliceContext s[2] = {0};
        for (int j = 0; j < 2; j++)
            s[j].h264 = &h;
        for (int i = 0; i < 7; i++) {
            int pitch = (int[]){29, 128, 113, 512, 1920, 64, 480}[(k+i)%7];
            h.mb_width = 1 + ((i+k)%48);
            if (k & 1)
                pitch = -pitch;
            if (i == 3 && k % 3 == 0)
                av_max_alloc(32);
            int a = stock_scratch(&s[0], pitch);
            int b = alloc_scratch_buffers(&s[1], pitch);
            av_max_alloc(SIZE_MAX);
            if (a != b)
                abort();
            for (int j = 0; j < 4; j++) {
                AvcScratchSlot x = avc_scratch_slot(&s[0], j), y = avc_scratch_slot(&s[1], j);
                void *p, *q;
                memcpy(&p, x.pointer, sizeof(p));
                memcpy(&q, y.pointer, sizeof(q));
                if (*x.capacity != *y.capacity || !p != !q)
                    abort();
                if (j >= 2 && p) {
                    if (memcmp(p, q, *x.capacity))
                        abort();
                    memset(p, i + 1, *x.capacity);
                    memset(q, i + 1, *y.capacity);
                }
            }
        }
        for (int j = 0; j < 2; j++)
            for (int i = 0; i < 4; i++)
                av_freep(avc_scratch_slot(&s[j], i).pointer);
    }
}

static void check_color(void)
{
    static const enum AVPixelFormat formats[] = {AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
        AV_PIX_FMT_YUVA444P, AV_PIX_FMT_YUV420P9, AV_PIX_FMT_YUV422P10, AV_PIX_FMT_YUV444P12, AV_PIX_FMT_GBRP14};
    static uint8_t bytes[2][4][8192];
    for (int k = 0; k < 768; k++) {
        uint32_t rng = 1+k;
        for (size_t i = 0; i < sizeof(bytes[0]); i++) {
            rng = rng * 1664525U + 1013904223U;
            ((uint8_t *)bytes[0])[i] = rng >> 24;
        }
        memcpy(bytes[1], bytes[0], sizeof(bytes[0]));
        int colors[4] = {k, 0x234 + k, 0xabc + k, -1};
        for (int j = 0; j < 2; j++) {
            AVFrame f = { .format = formats[k % FF_ARRAY_ELEMS(formats)],
                          .width = 9 + k % 29, .height = 2 + k % 17 };
            for (int i = 0; i < 4; i++) {
                f.linesize[i] = ((k >> (3+i)) & 1) ? -128 : 128;
                f.data[i] = bytes[j][i] + 4096;
            }
            if (j) color_frame(&f, colors);
            else stock_color(&f, colors);
        }
        if (memcmp(bytes[0], bytes[1], sizeof(bytes[0]))) {
            fprintf(stderr, "concealment color mismatch %d\n", k);
            exit(1);
        }
    }
}

typedef struct BufferAlloc { int calls, fail; } BufferAlloc;
static int get_buffer(AVCodecContext *c, AVFrame *frame, int flags)
{
    BufferAlloc *a = c->opaque;
    if (++a->calls == a->fail)
        return AVERROR(ENOMEM);
    return avcodec_default_get_buffer2(c, frame, flags);
}

typedef struct FrameState {
    int state[48], offsets[96], pool[4], visible[H264_MAX_PICTURE_COUNT], stride[4];
} FrameState;

static void frames(unsigned k, int checked, FrameState *states)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    BufferAlloc alloc = { .fail = k % 4 == 0 ? (int)(k % 3) + 1 : -1 };
    c->width = c->height = 64;
    c->thread_count = k & 1 ? 2 : 1;
    c->thread_type = FF_THREAD_SLICE;
    c->opaque = &alloc;
    c->get_buffer2 = get_buffer;
    if (avcodec_open2(c, codec, NULL) < 0)
        abort();
    H264Context *h = c->priv_data;
    SPS s = { .mb_width = 4, .mb_height = 4, .frame_mbs_only_flag = 1, .poc_type = 2,
              .log2_max_frame_num = 4, .log2_max_poc_lsb = 4, .bit_depth_luma = k % 5 == 0 ? 10 : 8,
              .chroma_format_idc = k % 4, .ref_frame_count = 2, .mb_aff = k & 1 };
    s.bit_depth_chroma = s.bit_depth_luma;
    s.vui.sar = (AVRational){1,1};
    PPS *pps = av_refstruct_allocz(sizeof(*pps));
    pps->sps = &s;
    h->ps.pps_list[0] = pps;
    h->slice_ctx[0].pps_id = 0;
    if (h264_init_ps(h, h->slice_ctx, 1) < 0)
        abort();
    h->decode_error_flags_pool = av_refstruct_pool_alloc(sizeof(atomic_int), 0);
    if (k % 3 == 0) {
        h->sei.common.film_grain_characteristics = av_refstruct_allocz(sizeof(*h->sei.common.film_grain_characteristics));
        h->sei.common.film_grain_characteristics->present = 1;
    }
    h->sei.common.unregistered.x264_build = k % 7 == 0 ? -1 : 51;
    for (int i = 0; i < 3; i++) {
        h->picture_structure = 1 + (k+i) % 3;
        h->droppable = (k+i) % 4 == 0;
        h->poc.frame_num = i;
        h->enable_er = k & 1;
        h->slice_ctx[0].slice_type = (k+i) % 2 ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
        if (i == 1 && k % 11 == 0)
            av_max_alloc(512);
        int rc = checked ? avc_start_picture(h) : stock_start(h);
        av_max_alloc(SIZE_MAX);
        H264Picture *p = h->cur_pic_ptr;
        FrameState o = { .state = {rc, alloc.calls, p ? p-h->DPB : -1, h->x264_build, h->mb_aff_frame,
                               h->postpone_filter, h->next_output_pic != NULL, h->nb_slice_ctx,
                               h->cur_pic.f->buf[0] != NULL} };
        if (p) {
            int shape[] = {p->field_picture, p->frame_num, p->f->pict_type, p->f->flags, p->needs_fg,
                p->f_grain->buf[0] != NULL, p->decode_error_flags != NULL, p->reference, p->field_poc[0],
                p->field_poc[1], p->qscale_table - p->qscale_table_base, p->mb_type - p->mb_type_base,
                p->motion_val[0] - p->motion_val_base[0], p->motion_val[1] - p->motion_val_base[1],
                p->mb_width, p->mb_height, p->mb_stride, p->pps == pps,
                p->f->buf[0]->data == h->cur_pic.f->buf[0]->data};
            memcpy(o.state+12, shape, sizeof(shape));
        }
        for (int j = 0; j < h->nb_slice_ctx; j++) {
            o.stride[2*j] = h->slice_ctx[j].linesize;
            o.stride[2*j+1] = h->slice_ctx[j].uvlinesize;
        }
        for (int j = 0; j < 4; j++)
            o.pool[j] = *avc_picture_pool(h, j) != NULL;
        for (int j = 0; j < H264_MAX_PICTURE_COUNT; j++)
            o.visible[j] = h->DPB[j].f->buf[0] != NULL;
        memcpy(o.offsets, h->block_offset, sizeof(o.offsets));
        states[i] = o;
        if (rc < 0) break;
        p->reference = k & 2 ? PICT_FRAME : 0;
    }
    avcodec_free_context(&c);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    check_scratch();
    check_color();
    for (unsigned k = 0; k < 192; k++) {
        FrameState a[3] = {0}, b[3] = {0};
        frames(k, 0, a);
        frames(k, 1, b);
        if (memcmp(a, b, sizeof(a))) {
            fprintf(stderr, "frame store mismatch %u\n", k);
            return 1;
        }
    }
    puts("896 scratch resizes, 768 complete plane allocations and 192 three-frame storage histories matched");
}
