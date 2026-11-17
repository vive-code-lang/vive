/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/threadprogress.h"

typedef struct State {
    int allocations, initialized, resets, rows, serial_calls, list_calls;
    int status, local_count, progress_count, slice_idx, slice_ready, shared_error;
    int offset[4], size[4], qp[4], first[4], worker_links[4], cb, cr, data;
} State;

static State *observed;
static unsigned fail_alloc, fail_progress;
static int list_result;

static int fail(void) { return ++observed->allocations == fail_alloc; }
static void *local_pool(size_t n, size_t size) { return fail() ? NULL : av_malloc_array(n, size); }
static void *progress_pool(void *p, size_t n, size_t size) { return fail() ? NULL : av_realloc_array(p, n, size); }
static void *results(size_t n, size_t size) { return fail() ? NULL : av_calloc(n, size); }
static int initialize(struct ThreadProgress *p, int initial)
{
    return ++observed->initialized == fail_progress ? -77 : 0;
}
static void reset(struct ThreadProgress *p) { observed->resets++; }
static int lists(HEVCContext *s) { observed->list_calls++; return list_result; }
static int hls_decode_entry(HEVCContext *s, GetBitContext *gb) { observed->serial_calls++; return 17; }
static int hls_decode_entry_wpp(AVCodecContext *c, void *state, int row, int worker) {
    observed->rows++;
    return row == 1 ? -11 : 3 + row;
}
static int execute(AVCodecContext *c, int (*fn)(AVCodecContext *, void *, int, int),
                   void *locals, int *ret, int n)
{
    for (int i = 0; i < n; i++)
        ret[i] = fn(c, locals, i, i % c->thread_count);
    return 0;
}

#define av_malloc_array local_pool
#define av_realloc_array progress_pool
#define av_calloc results
#define ff_thread_progress_init initialize
#define ff_thread_progress_reset reset
#define ff_hevc_slice_rpl lists
#undef FF_HW_CALL
#define FF_HW_CALL(...) (-21)
#define decode_slice_data stock_slice_data
#include "stock_schedule.inc"
#undef decode_slice_data
#include "entry_adapter.h"
#undef av_malloc_array
#undef av_realloc_array
#undef av_calloc

static void run(State *out, int side, unsigned test, unsigned mode)
{
    int map[20], marks[20] = { 0 }, off[4] = { -1, -2, -3, -4 }, size[4] = { -5, -6, -7, -8 };
    unsigned widths[3] = { 3, 2, 4 };
    uint8_t bytes[32] = { 0 };
    for (unsigned j = 0; j < 20; j++)
        map[j] = j;
    observed = out;
    fail_alloc = test % 4;
    fail_progress = test / 4 % 5;
    list_result = mode == 6 ? -41 : 0;
    HEVCContext *s = av_mallocz(sizeof(*s));
    HEVCSPS sps = { .ctb_width = 4, .ctb_height = 5 };
    HEVCPPS pps = { .sps = &sps, .ctb_addr_rs_to_ts = map, .ctb_addr_ts_to_rs = map,
                    .num_tile_columns = mode == 1 ? 2 : 1, .num_tile_rows = 1,
                    .entropy_coding_sync_enabled_flag = mode != 8, .cu_qp_delta_enabled_flag = test & 1 };
    AVCodecContext codec = { .thread_count = 4, .active_thread_type = FF_THREAD_SLICE,
                             .execute2 = execute };
    if (mode == 2)
        codec.hwaccel = (const AVHWAccel *)(uintptr_t)1;
    if (mode == 3)
        codec.profile = AV_PROFILE_HEVC_SCC;
    if (mode == 7)
        marks[0] = -1;
    s->avctx = &codec;
    s->pps = &pps;
    s->sh.slice_ctb_addr_rs = mode == 4 ? 15 : 1;
    s->sh.dependent_slice_segment_flag = mode == 7;
    s->sh.slice_type = mode == 9 ? HEVC_SLICE_I : HEVC_SLICE_P;
    s->sh.num_entry_point_offsets = 3;
    s->sh.entry_point_offset = widths;
    s->sh.offset = off;
    s->sh.size = size;
    s->sh.data_offset = 1;
    s->sh.slice_qp = -4;
    s->layers[0].tab_slice_address = marks;
    s->nb_local_ctx = 1;
    s->local_ctx = av_mallocz(sizeof(*s->local_ctx));
    s->local_ctx[0].qp_y = 9;
    s->local_ctx[0].tu.cu_qp_offset_cb = 7;
    s->local_ctx[0].tu.cu_qp_offset_cr = -3;
    atomic_init(&s->wpp_err, 1);
    H2645NAL nal = { .data = bytes, .size = mode == 5 ? 5 : sizeof(bytes) };
    out->status = side ? decode_slice_data(s, &s->layers[0], &nal, NULL)
                       : stock_slice_data(s, &s->layers[0], &nal, NULL);
    out->local_count = s->nb_local_ctx;
    out->progress_count = s->nb_wpp_progress;
    out->slice_idx = s->slice_idx;
    out->slice_ready = s->slice_initialized;
    out->shared_error = atomic_load(&s->wpp_err);
    out->data = s->data == bytes;
    memcpy(out->offset, off, sizeof(off));
    memcpy(out->size, size, sizeof(size));
    for (unsigned i = 0; i < s->nb_local_ctx; i++) {
        out->qp[i] = s->local_ctx[i].qp_y;
        out->first[i] = s->local_ctx[i].first_qp_group;
        out->worker_links[i] = (s->local_ctx[i].parent == s) |
                                (s->local_ctx[i].logctx == &codec) << 1 |
                                (s->local_ctx[i].common_cabac_state == &s->cabac) << 2;
    }
    out->cb = s->local_ctx[0].tu.cu_qp_offset_cb;
    out->cr = s->local_ctx[0].tu.cu_qp_offset_cr;
    av_free(s->local_ctx);
    av_free(s->wpp_progress);
    av_free(s);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned mode = 0; mode < 10; mode++)
        for (unsigned fault = 0; fault < 20; fault++) {
            State stock = { 0 }, surface = { 0 };
            run(&stock, 0, fault, mode);
            run(&surface, 1, fault, mode);
            if (memcmp(&stock, &surface, sizeof(stock))) {
                fprintf(stderr, "slice schedule %u fault %u, status %d/%d\n",
                        mode, fault, stock.status, surface.status);
                return 1;
            }
        }
    puts("200 slice schedules, allocator and progress failures matched stock");
    return 0;
}
