/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise both implementations in the same configured FFmpeg process. */
#define UNCHECKED_BITSTREAM_READER 1
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavutil/thread.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/internal.h"

typedef struct Allocation { int kind; size_t count, size; } Allocation;
typedef struct Trace {
    Allocation events[2 * H264_MAX_PICTURE_COUNT + 20];
    unsigned count, refused;
} Trace;
static Trace trace;
static unsigned refuse_at;

static int event(int kind, size_t count, size_t size)
{
    trace.events[trace.count++] = (Allocation){ kind, count, size };
    if (trace.count == refuse_at) {
        trace.refused++;
        return 1;
    }
    return 0;
}

static void *checked_calloc(size_t n, size_t size)
{
    return event('A', n, size) ? NULL : av_calloc(n, size);
}

static AVFrame *checked_frame(void)
{
    return event('F', 1, 0) ? NULL : av_frame_alloc();
}

static AVRefStructPool *checked_pool(size_t size, unsigned flags)
{
    return event('P', flags, size) ? NULL : av_refstruct_pool_alloc(size, flags);
}

static int checked_once(AVOnce *unused, void (*run)(void))
{
    static AVOnce shared = AV_ONCE_INIT;
    return event('O', 0, 0) ? EAGAIN : ff_thread_once(&shared, run);
}

#if CONFIG_ERROR_RESILIENCE
static int checked_er(ERContext *er)
{
    return event('E', 0, 0) ? AVERROR(EIO) : ff_er_init(er);
}
#define ff_er_init checked_er
#endif

#define av_calloc checked_calloc
#define av_frame_alloc checked_frame
#define av_refstruct_pool_alloc checked_pool
#undef ff_thread_once
#define ff_thread_once checked_once
#define ff_h264_free_tables stock_free_tables
#define ff_h264_alloc_tables stock_alloc_tables
#define ff_h264_slice_context_init stock_slice_init
#define h264_decode_init stock_open
#define h264_decode_end stock_close
#include "libavcodec/h264dec.c"
#undef ff_h264_free_tables
#undef ff_h264_alloc_tables
#undef ff_h264_slice_context_init
#undef h264_decode_init
#undef h264_decode_end
#include "lifecycle_adapter.h"
#undef av_calloc
#undef av_frame_alloc
#undef av_refstruct_pool_alloc

typedef struct Fixture {
    H264Context h;
    AVCodecContext av;
    AVCodecInternal internal;
    H264SliceContext slices[3];
} Fixture;
static Fixture fixtures[2];
static Trace traces[2];
static int status[2];

static int same_trace(void)
{
    const Trace *a = &traces[0], *b = &traces[1];
    if (a->count != b->count || a->refused != b->refused)
        return 0;
    for (unsigned i = 0; i < a->count; i++)
        if (a->events[i].kind != b->events[i].kind || a->events[i].count != b->events[i].count ||
            a->events[i].size != b->events[i].size)
            return 0;
    return 1;
}

static void prepare(Fixture *f)
{
    memset(f, 0, sizeof(*f));
    f->av.av_class = avcodec_get_class();
    f->av.codec_id = AV_CODEC_ID_H264;
    f->av.width = 320;
    f->av.height = 240;
    f->av.internal = &f->internal;
    f->av.priv_data = &f->h;
    f->h.avctx = &f->av;
}

static void *table(H264Context *h, size_t field)
{
    void *p;
    memcpy(&p, (uint8_t *)h + vdcl_tables[field].member, sizeof(p));
    return p;
}

static int check_tables(int w, int height, int slices)
{
    for (int i = 0; i < 2; i++) {
        Fixture *f = &fixtures[i];
        prepare(f);
        H264Context *h = &f->h;
        h->mb_width = w;
        h->mb_height = height;
        h->mb_num = w * height;
        h->mb_stride = w + 1;
        h->b_stride = 4 * w + 1;
        h->nb_slice_ctx = slices;
        h->slice_ctx = f->slices;
        memset(&trace, 0, sizeof(trace));
        status[i] = i ? ff_h264_alloc_tables(h) : stock_alloc_tables(h);
        traces[i] = trace;
    }
    if (status[0] != status[1] || !same_trace())
        return 1;
    H264Context *a = &fixtures[0].h, *b = &fixtures[1].h;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(vdcl_tables); i++) {
        const void *pa = table(a, i), *pb = table(b, i);
        if (!!pa != !!pb)
            return 2;
        if (pa && i < 13) {
            const Allocation *call = &trace.events[i];
            if (memcmp(pa, pb, call->count * call->size))
                return 3;
        }
    }
    if (!!a->slice_table != !!b->slice_table ||
        (a->slice_table && a->slice_table - a->slice_table_base != b->slice_table - b->slice_table_base))
        return 4;
    if (a->dc_val_base)
        for (int i = 0; i < 3; i++)
            if (a->er.dc_val[i] - a->dc_val_base != b->er.dc_val[i] - b->dc_val_base)
                return 5;
    for (int i = 0; i < 2; i++) {
        H264Context *h = &fixtures[i].h;
        H264SliceContext *sl = h->slice_ctx;
        if (h->slice_table && (sl->intra4x4_pred_mode != h->intra4x4_pred_mode ||
                sl->mvd_table[0] != h->mvd_table[0] || sl->mvd_table[1] != h->mvd_table[1]))
            return 6;
        memset(sl[0].ref_cache, 13, sizeof(sl[0].ref_cache));
        if (i)
            ff_h264_slice_context_init(h, sl);
        else
            stock_slice_init(h, sl);
        if (sl->er != &h->er)
            return 7;
        for (int j = 0; j < slices; j++) {
            sl[j].bipred_scratchpad = av_malloc(4);
            sl[j].edge_emu_buffer = av_malloc(4);
            sl[j].top_borders[0] = av_malloc(4);
            sl[j].top_borders[1] = av_malloc(4);
            sl[j].bipred_scratchpad_allocated = sl[j].edge_emu_buffer_allocated = 4;
            sl[j].top_borders_allocated[0] = sl[j].top_borders_allocated[1] = 4;
        }
        (i ? ff_h264_free_tables : stock_free_tables)(h);
        (i ? ff_h264_free_tables : stock_free_tables)(h);
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(vdcl_tables); j++)
            if (table(h, j))
                return 8;
        for (int j = 0; j < slices; j++)
            if (sl[j].bipred_scratchpad || sl[j].edge_emu_buffer ||
                sl[j].top_borders[0] || sl[j].top_borders[1] ||
                sl[j].bipred_scratchpad_allocated || sl[j].edge_emu_buffer_allocated ||
                sl[j].top_borders_allocated[0] || sl[j].top_borders_allocated[1])
                return 9;
    }
    return memcmp(a->slice_ctx->ref_cache, b->slice_ctx->ref_cache, sizeof(a->slice_ctx->ref_cache)) != 0;
}

static int compare_contexts(void)
{
    H264Context *a = &fixtures[0].h, *b = &fixtures[1].h;
    if (!!a->slice_ctx != !!b->slice_ctx || a->nb_slice_ctx != b->nb_slice_ctx ||
        !!a->decode_error_flags_pool != !!b->decode_error_flags_pool ||
        a->enable_er != b->enable_er || a->cur_chroma_format_idc != b->cur_chroma_format_idc ||
        a->width_from_caller != b->width_from_caller || a->height_from_caller != b->height_from_caller ||
        a->next_outputed_poc != b->next_outputed_poc || a->poc.prev_poc_msb != b->poc.prev_poc_msb ||
        a->poc.prev_frame_num != b->poc.prev_frame_num || memcmp(a->last_pocs, b->last_pocs, sizeof(a->last_pocs)))
        return 1;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(a->DPB) + 2; i++) {
        H264Picture *pa = i < FF_ARRAY_ELEMS(a->DPB) ? &a->DPB[i] :
                          i == FF_ARRAY_ELEMS(a->DPB) ? &a->cur_pic : &a->last_pic_for_ec;
        H264Picture *pb = i < FF_ARRAY_ELEMS(b->DPB) ? &b->DPB[i] :
                          i == FF_ARRAY_ELEMS(b->DPB) ? &b->cur_pic : &b->last_pic_for_ec;
        if (!!pa->f != !!pb->f || !!pa->f_grain != !!pb->f_grain)
            return 2;
    }
    for (int i = 0; i < a->nb_slice_ctx; i++)
        if ((a->slice_ctx[i].h264 == a) != (b->slice_ctx[i].h264 == b))
            return 3;
    return 0;
}

static int check_open(int threads, int er, int extra)
{
    static uint8_t bad_data[6 + AV_INPUT_BUFFER_PADDING_SIZE] = {1, 66, 0, 9, 255, 225};
    for (int i = 0; i < 2; i++) {
        Fixture *f = &fixtures[i];
        prepare(f);
        f->av.active_thread_type = threads;
        f->av.thread_count = 3;
        f->h.enable_er = er;
        f->internal.is_copy = extra == 3;
        if (extra) {
            f->av.extradata = bad_data;
            f->av.extradata_size = 6;
            f->av.err_recognition = extra > 1 ? AV_EF_EXPLODE : 0;
        }
        memset(&trace, 0, sizeof(trace));
        status[i] = (i ? h264_decode_init : stock_open)(&f->av);
        traces[i] = trace;
    }
    if (status[0] != status[1] || !same_trace() || compare_contexts())
        return 1;
    stock_close(&fixtures[0].av);
    h264_decode_end(&fixtures[1].av);
    if (compare_contexts() || fixtures[1].h.nb_slice_ctx || fixtures[1].h.slice_ctx ||
        fixtures[1].h.decode_error_flags_pool || fixtures[1].h.cur_pic.f || fixtures[1].h.last_pic_for_ec.f)
        return 2;
    return 0;
}

int main(void)
{
    unsigned table_runs = 0, open_runs = 0;
    av_log_set_level(AV_LOG_QUIET);
    for (int dim = 1; dim <= 4; dim++)
        for (refuse_at = 1;; refuse_at++) {
            int result = check_tables(dim * 3, dim + 1, 1 + dim % 3);
            if (result) {
                fprintf(stderr, "table geometry %d refusal %u mismatch %d\n", dim, refuse_at, result);
                return 1;
            }
            table_runs++;
            if (!traces[0].refused)
                break;
        }
    for (int mode = 0; mode < 3; mode++)
        for (int extra = 0; extra < 4; extra++)
            for (refuse_at = 1;; refuse_at++) {
                int result = check_open(mode == 1 ? FF_THREAD_FRAME : mode == 2 ? FF_THREAD_SLICE : 0,
                                        extra & 1 ? 1 : -1, extra);
                if (result) {
                    fprintf(stderr, "open mode %d extra %d refusal %u mismatch %d\n",
                            mode, extra, refuse_at, result);
                    return 1;
                }
                open_runs++;
                if (!traces[0].refused)
                    break;
            }
    printf("%u table lifecycles and %u decoder open/close lifecycles matched stock\n", table_runs, open_runs);
    return 0;
}
