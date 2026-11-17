/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <hevc_cbs_sei_adapter.h>

#ifdef READ
#define HSEI_CURSOR .gb = rw, .start = get_bits_count(rw)
#define HSEI_WRITE 0
#else
#define HSEI_CURSOR .pb = rw
#define HSEI_WRITE 1
#endif

#define HS_ARGS_0 (uintptr_t)&job
#define HS_ARGS_1 (uintptr_t)&job, HSEI_WRITE
#define HS_ARGS_2 (uintptr_t)&job, FF_ARRAY_ELEMS(current->num_nalus_in_du_minus1)
#define HS_PAYLOAD(fn, type, title, symbol, mode) \
    SEI_FUNC(fn, (CodedBitstreamContext *ctx, RWContext *rw, type *current, SEIMessageState *sei)) \
    { \
        HSEIJob job = { .ctx = ctx, .h265 = ctx->priv_data, .current = current, .state = sei, \
                        HSEI_CURSOR, .error = AVERROR_INVALIDDATA }; \
        job.sps = job.h265->active_sps; \
        ff_cbs_trace_header(ctx, title); \
        return vive_hsei_##symbol(HS_ARGS_##mode) ? 0 : job.error; \
    }
#include <hevc_cbs_sei_payloads.inc>
#undef HS_PAYLOAD
#undef HS_ARGS_0
#undef HS_ARGS_2
#undef HS_ARGS_1
#undef HSEI_CURSOR
#undef HSEI_WRITE
