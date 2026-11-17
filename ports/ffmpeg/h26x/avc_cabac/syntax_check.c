/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/h264_cabac.c"
#define ff_h264_init_cabac_states checked_init
static void checked_init(const H264Context *h, H264SliceContext *sl);
#define decode_cabac_field_decoding_flag checked_field
#define decode_cabac_intra_mb_type checked_intra
#define decode_cabac_mb_skip checked_skip
#define decode_cabac_mb_intra4x4_pred_mode checked_i4
#define decode_cabac_mb_chroma_pre_mode checked_chroma
#define decode_cabac_mb_cbp_luma checked_luma_cbp
#define decode_cabac_mb_cbp_chroma checked_chroma_cbp
#define decode_cabac_p_mb_sub_type checked_p
#define decode_cabac_b_mb_sub_type checked_b
#define decode_cabac_mb_ref checked_ref
#define decode_cabac_mb_mvd checked_mvd
#include "avc_cabac_adapter.h"

/* These three public Surface procedures are inlined into larger production
 * workers. The direct oracle exports them individually. */
#define AVC_PROBE_INPUT const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t
#define AVC_PROBE_OUTPUT uint64_t *, uint64_t *, uint64_t *, uint64_t *
bool vive_avc_cabac_intra4(AVC_PROBE_INPUT, uint64_t, AVC_PROBE_OUTPUT);
bool vive_avc_cabac_intra_type(AVC_PROBE_INPUT, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, AVC_PROBE_OUTPUT);
FFViveAvcNeighbors vive_avc_cabac_chroma_mode;
#undef AVC_PROBE_INPUT
#undef AVC_PROBE_OUTPUT
static int decode_cabac_intra_mb_type(H264SliceContext *sl, int base, int intra)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_intra_type(AVC_INPUT(sl, io), base, intra, sl->left_type[LTOP],
                                        sl->top_type, sl->cabac.bytestream - sl->cabac.bytestream_start,
                                        AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_intra4x4_pred_mode(H264SliceContext *sl, int prediction)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    av_assert0(vive_avc_cabac_intra4(AVC_INPUT(sl, io), prediction, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}

static int decode_cabac_mb_chroma_pre_mode(const H264Context *h, H264SliceContext *sl)
{
    AVCBinResult io = { .input = ff_vive_avc_cabac_input(sl->h264, &sl->cabac) };
    unsigned left = sl->left_type[LTOP] ? h->chroma_pred_mode_table[sl->left_mb_xy[0]] : 0;
    unsigned top = sl->top_type ? h->chroma_pred_mode_table[sl->top_mb_xy] : 0;
    av_assert0(vive_avc_cabac_chroma_mode(AVC_INPUT(sl, io), left, top, AVC_OUTPUT(io)));
    return avc_cabac_result(sl, &io);
}


#undef ff_h264_init_cabac_states
#undef decode_cabac_field_decoding_flag
#undef decode_cabac_intra_mb_type
#undef decode_cabac_mb_skip
#undef decode_cabac_mb_intra4x4_pred_mode
#undef decode_cabac_mb_chroma_pre_mode
#undef decode_cabac_mb_cbp_luma
#undef decode_cabac_mb_cbp_chroma
#undef decode_cabac_p_mb_sub_type
#undef decode_cabac_b_mb_sub_type
#undef decode_cabac_mb_ref
#undef decode_cabac_mb_mvd

static H264Context h;
static H264SliceContext a, b;
static uint32_t random_state = 0x9833ac;
static unsigned checks;

static uint32_t draw(void)
{
    random_state = random_state * 1664525U + 1013904223U;
    return random_state;
}

static void equal(const char *op, int expected, int actual)
{
    if (expected != actual || a.cabac.low != b.cabac.low || a.cabac.range != b.cabac.range ||
        a.cabac.bytestream != b.cabac.bytestream ||
        memcmp(a.cabac_state, b.cabac_state, sizeof(a.cabac_state))) {
        fprintf(stderr, "%s case %u: value %d/%d low %d/%d range %d/%d consumed %td/%td\n",
                op, checks, expected, actual, a.cabac.low, b.cabac.low, a.cabac.range, b.cabac.range,
                a.cabac.bytestream - a.cabac.bytestream_start, b.cabac.bytestream - b.cabac.bytestream_start);
        exit(1);
    }
    ++checks;
}

int main(void)
{
    static uint8_t input[256], chroma[160];
    static uint16_t slices[160];
    static uint32_t types[160];
    static SPS sps;
    unsigned matrices = 0;
    h.ps.sps = &sps;
    h.mb_stride = 10;
    h.cur_pic.mb_type = types + 32;
    h.slice_table = slices + 32;
    h.chroma_pred_mode_table = chroma + 32;
    av_log_set_level(AV_LOG_QUIET);

    for (int depth = 8; depth <= 14; ++depth) {
        sps.bit_depth_luma = depth;
        for (int kind = 0; kind < 4; ++kind) {
            a.slice_type_nos = b.slice_type_nos = kind ? AV_PICTURE_TYPE_P : AV_PICTURE_TYPE_I;
            a.cabac_init_idc = b.cabac_init_idc = kind ? kind - 1 : 0;
            for (int q = -5; q <= 100; ++q) {
                a.qscale = b.qscale = q;
                ff_h264_init_cabac_states(&h, &a);
                checked_init(&h, &b);
                if (memcmp(a.cabac_state, b.cabac_state, sizeof(a.cabac_state)))
                    return 1;
                matrices++;
            }
        }
    }
    for (int trial = 0; trial < 10000; ++trial) {
        int length = 16 + draw() % 136, odd = draw() & 1;
        for (int i = 0; i < length; ++i)
            input[i] = draw() >> 24;
        memset(input + length, 0, sizeof(input) - length);
        if (ff_init_cabac_decoder(&a.cabac, input + odd, length - odd) < 0)
            continue;
        for (int i = 0; i < 160; ++i) {
            types[i] = draw();
            slices[i] = (draw() >> 24) % 3;
            chroma[i] = (draw() >> 24) % 4;
        }
        for (size_t i = 0; i < sizeof(a.cabac_state); ++i)
            a.cabac_state[i] = (draw() >> 24) % 126;
        for (size_t i = 0; i < sizeof(a.ref_cache); ++i)
            ((uint8_t *)a.ref_cache)[i] = (draw() >> 24) % 6 - 2;
        for (size_t i = 0; i < sizeof(a.direct_cache); ++i)
            a.direct_cache[i] = draw() >> 24;
        h.mb_aff_frame = (draw() >> 24) & 1;
        h.picture_structure = 1 + (draw() >> 24) % 3;
        a.h264 = &h;
        a.slice_type_nos = (draw() >> 24) & 1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
        a.mb_x = (draw() >> 24) & 7;
        int y = (draw() >> 24) & 7;
        a.mb_xy = a.mb_x + y * h.mb_stride;
        a.left_mb_xy[0] = a.mb_xy - 1;
        a.top_mb_xy = a.mb_xy - h.mb_stride;
        a.mb_field_decoding_flag = (draw() >> 24) & 1;
        a.slice_num = (draw() >> 24) % 3;
        a.top_type = (draw() >> 24) & 7;
        a.left_type[LTOP] = (draw() >> 24) & 7;
        a.left_cbp = draw() & 63;
        a.top_cbp = draw() & 63;
        int pred = (draw() >> 24) % 9, intra = (draw() >> 24) & 1;
        int base = intra ? 3 : 17, n = (draw() >> 24) & 15, list = (draw() >> 24) & 1;
        int sum = (draw() >> 24), expected_abs = -71, actual_abs = -71;
        b = a;
        equal("field", decode_cabac_field_decoding_flag(&h, &a), checked_field(&h, &b));
        int mb_type = decode_cabac_intra_mb_type(&a, base, intra);
        equal("intra", mb_type, checked_intra(&b, base, intra));
        /* I_PCM terminates arithmetic coding. A real slice loads raw pixels
         * and initializes a new CABAC decoder before reading further bins. */
        if (mb_type == 25)
            continue;
        equal("skip", decode_cabac_mb_skip(&h, &a, a.mb_x, y), checked_skip(&h, &b, b.mb_x, y));
        equal("intra4", decode_cabac_mb_intra4x4_pred_mode(&a, pred), checked_i4(&b, pred));
        equal("chroma", decode_cabac_mb_chroma_pre_mode(&h, &a), checked_chroma(&h, &b));
        equal("cbp luma", decode_cabac_mb_cbp_luma(&a), checked_luma_cbp(&b));
        equal("cbp chroma", decode_cabac_mb_cbp_chroma(&a), checked_chroma_cbp(&b));
        equal("P sub", decode_cabac_p_mb_sub_type(&a), checked_p(&b));
        equal("B sub", decode_cabac_b_mb_sub_type(&a), checked_b(&b));
        equal("ref", decode_cabac_mb_ref(&a, list, n), checked_ref(&b, list, n));
        equal("mvd", decode_cabac_mb_mvd(&a, 40, sum, &expected_abs), checked_mvd(&b, 40, sum, &actual_abs));
        if (expected_abs != actual_abs)
            return 1;
    }
    printf("%u complete 1024-entry probability banks and %u syntax transitions match stock\n", matrices, checks);
}
