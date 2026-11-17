/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/h264_slice.c"
#include "avc_filter_control_adapter.h"
#include "avc_slice_queue_adapter.h"
#include <stdio.h>

static void put_bit(uint8_t *data, int *pos, unsigned bit)
{
    data[*pos >> 3] |= (bit & 1) << (7 - (*pos & 7));
    ++*pos;
}

static void put_ue(uint8_t *data, int *pos, unsigned value)
{
    unsigned n = value + 1, length = 0;
    for (unsigned x = n; x >>= 1; ) ++length;
    for (unsigned i = 0; i < length; i++) put_bit(data, pos, 0);
    for (int i = length; i >= 0; --i) put_bit(data, pos, n >> i);
}

static unsigned signed_code(int value)
{
    return value > 0 ? 2 * value - 1 : -2 * value;
}

static int parameter_cases(void)
{
    static H264Context h;
    static H264SliceContext sl;
    static PPS pps;
    int cases = 0;
    for (int prefix = 0; prefix < 8; ++prefix)
        for (int id = -1; id <= 4; ++id)
            for (int alpha = -7; alpha <= 7; ++alpha)
                for (int beta = -7; beta <= 7; ++beta) {
                    uint8_t data[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
                    int pos = prefix, mode = 1, a = 0, b = 0, rc = 0;
                    pps.deblocking_filter_parameters_present = id >= 0;
                    if (id >= 0) {
                        put_ue(data, &pos, id);
                        if (id > 2) rc = AVERROR_INVALIDDATA;
                        else {
                            mode = id < 2 ? !id : 2;
                            if (mode) {
                                put_ue(data, &pos, signed_code(alpha));
                                put_ue(data, &pos, signed_code(beta));
                                if (abs(alpha) > 6 || abs(beta) > 6) rc = AVERROR_INVALIDDATA;
                                else { a = alpha * 2; b = beta * 2; }
                            }
                        }
                    }
                    init_get_bits8(&sl.gb, data, 32); skip_bits_long(&sl.gb, prefix);
                    sl.deblocking_filter = sl.slice_alpha_c0_offset = sl.slice_beta_offset = 3;
                    int ret = ff_vive_filter_params(&h, &sl, &pps);
                    if (ret != rc || sl.deblocking_filter != mode || sl.slice_alpha_c0_offset != a ||
                        sl.slice_beta_offset != b || get_bits_count(&sl.gb) != pos) {
                        fprintf(stderr, "filter header mismatch: prefix %d id %d offsets %d/%d\n",
                                prefix, id, alpha, beta);
                        return -1;
                    }
                    ++cases;
                }
    return cases;
}

typedef struct Dispatch {
    int next[5], count, delay, serial;
} Dispatch;

static int execute(AVCodecContext *av, int (*worker)(AVCodecContext *, void *), void *data,
                   int *results, int count, int stride)
{
    Dispatch *trace = av->opaque;
    H264Context *h = av->priv_data;
    trace->count = count;
    for (int i = 0; i < count; i++) {
        H264SliceContext *sl = (void *)((uint8_t *)data + i * stride);
        trace->next[i] = sl->next_slice_idx;
        sl->mb_x = (i + 2) % h->mb_width;
        sl->mb_y = (trace->serial + 2*i) % (h->mb_height + 1);
        sl->deblocking_filter = 0;
    }
    h->postpone_filter = trace->delay;
    return 17;
}

static int queues(void)
{
    static H264Context all[2];
    static H264SliceContext slices[2][5];
    static AVCodecContext codecs[2];
    static SPS sps;
    static PPS pps;
    for (int t = 0; t < 256; ++t) {
        Dispatch trace[2] = {0};
        for (int side = 0; side < 2; side++) {
            H264Context *h = &all[side];
            AVCodecContext *av = &codecs[side];
            H264SliceContext *sl = slices[side];
            trace[side].serial = t;
            trace[side].delay = t & 1;
            h->avctx = av;
            h->slice_ctx = sl;
            h->nb_slice_ctx_queued = t % 6 ? 2 + (t % 4) : 0;
            h->mb_width = h->mb_height = 7;
            h->mb_y = -1;
            h->postpone_filter = 0;
            h->mb_aff_frame = !!(t & 8);
            h->picture_structure = (t & 16) ? PICT_FRAME : PICT_TOP_FIELD;
            h->ps.pps = &pps;
            h->ps.sps = &sps;
            av->opaque = &trace[side];
            av->priv_data = h;
            av->hwaccel = t % 7 == 0 ? (const AVHWAccel *)&sps : NULL;
            av->execute = execute;
            memset(sl, 0, sizeof(slices[side]));
            for (int i = 0; i < 5; ++i) {
                sl[i].next_slice_idx = -18;
                sl[i].mb_x = sl[i].resync_mb_x = (t + i * (t % 3)) % 7;
                sl[i].mb_y = sl[i].resync_mb_y = (t + i * (t % 5)) % 7;
                sl[i].qscale = 10;
            }
            int ret = side ? ff_vive_slice_queue(h) : ff_h264_execute_decode_slices(h);
            if (ret) return -1;
        }
        if (memcmp(&trace[0], &trace[1], sizeof(trace[0])) ||
            memcmp(slices[0], slices[1], sizeof(slices[0])) ||
            all[0].nb_slice_ctx_queued != all[1].nb_slice_ctx_queued ||
            all[0].postpone_filter != all[1].postpone_filter || all[0].mb_y != all[1].mb_y) {
            fprintf(stderr, "queued slice bounds or deferred-row state mismatch at %d\n", t);
            return -1;
        }
    }
    return 256;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    int params = parameter_cases(), calls = queues();
    if (params < 0 || calls < 0) return 1;
    printf("%d filter parameter/cursor cases and %d slice-thread queues passed\n", params, calls);
    return 0;
}
