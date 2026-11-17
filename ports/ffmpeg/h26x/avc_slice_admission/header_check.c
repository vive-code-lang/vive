/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/put_golomb.h"

int stock_header(const H264Context *, H264SliceContext *, const H2645NAL *);
int surface_header(const H264Context *, H264SliceContext *, const H2645NAL *);

static H264Context h;
static H264SliceContext a, b;
static AVCodecContext avctx;
static SPS sps;
static PPS pps;
static uint32_t seed = 0x6341b481;

static unsigned draw(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

int surface_ref_map(H264Context *, H264SliceContext *, uint8_t *, size_t, int, int, int);

/* A has both a short and long ID, B has a hole before its long ID,
 * C has two short IDs, D is absent, and E has no frame buffer. */
static int reference_maps(void)
{
    static H264Picture pictures[5];
    static AVFrame frames[5];
    const int ids[5] = { 7, 5, 2, 60, 60 };
    unsigned cases = 0;
    for (int i = 0; i < 5; i++) {
        pictures[i].f = &frames[i];
        if (i != 4 && !(frames[i].buf[0] = av_buffer_alloc(1))) return 1;
    }
    h.short_ref_count = h.long_ref_count = 4;
    h.short_ref[0] = &pictures[0];
    h.short_ref[1] = &pictures[1];
    h.short_ref[2] = h.short_ref[3] = &pictures[2];
    h.long_ref[1] = &pictures[1];
    h.long_ref[3] = &pictures[0];
    for (int list = 0; list < 2; list++) {
        for (int i = 0; i < 48; i++) {
            a.ref_list[list][i].parent = &pictures[(i + list) % 5];
            a.ref_list[list][i].reference = (7 * i + list) & 3;
        }
        for (int mode = 0; mode < 66; mode++) {
            const unsigned big = mode & 1, count = mode >> 1;
            uint8_t row[256];
            memset(row, 0xd5, sizeof(row));
            if (!surface_ref_map(&h, &a, row, sizeof(row), list, count, big)) return 1;
            for (unsigned slot = 0; slot < 64; slot++) {
                uint32_t want = UINT32_MAX;
                if (slot >= 52) {
                    want = 0xd5d5d5d5U;
                } else if (slot > 1 && slot != 18 && slot != 19) {
                    unsigned i = slot < 18 ? slot - 2 : (slot - 20) / 2;
                    unsigned ref = slot < 18 ? i : slot - 4;
                    unsigned id = i < count ? ids[(i + list) % 5] : 60;
                    want = 4 * id + a.ref_list[list][ref].reference;
                }
                uint32_t got = big ? AV_RB32(row + 4 * slot) : AV_RL32(row + 4 * slot);
                if (got != want) {
                    fprintf(stderr, "list %d count %u big %u slot %u: %u != %u\n", list, count, big, slot, got, want);
                    return 1;
                }
            }
            cases++;
        }
    }
    for (int i = 0; i < 4; i++) av_buffer_unref(&frames[i].buf[0]);
    printf("%u frame/field reference maps matched in both byte orders\n", cases);
    return 0;
}

int main(void)
{
    enum { CASES = 12500 };
    unsigned accepted = 0, refused = 0;
    h.avctx = &avctx;
    h.ps.pps_list[0] = &pps;
    pps.sps = &sps;
    av_log_set_level(AV_LOG_QUIET);
    for (int run = 0; run < CASES; run++) {
        uint8_t src[256 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        PutBitContext w;
        H2645NAL nal = { .ref_idc = (draw() % 4), .type = run % 9 == 0 ? H264_NAL_IDR_SLICE : H264_NAL_SLICE };
        int kind = run % 5, field = draw() & 1, number = draw() & 15, id = run % 17 == 0;
        int first = draw() & 1, depth = 8 + (draw() % 5);
        avctx.err_recognition = run & 1 ? AV_EF_EXPLODE : 0;
        h.poc.frame_num = number + (run % 23 == 0);
        h.current_slice = !first;
        sps.frame_mbs_only_flag = draw() & 1;
        sps.direct_8x8_inference_flag = run % 7 != 0;
        sps.log2_max_frame_num = 4;
        sps.bit_depth_luma = depth;
        sps.log2_max_poc_lsb = 5;
        sps.poc_type = draw() % 3;
        sps.chroma_format_idc = draw() % 4;
        sps.delta_pic_order_always_zero_flag = draw() & 1;
        pps.pic_order_present = draw() & 1;
        pps.redundant_pic_cnt_present = draw() & 1;
        pps.cabac = draw() & 1;
        pps.init_qp = 26;
        pps.deblocking_filter_parameters_present = draw() & 1;
        pps.ref_count[0] = pps.ref_count[1] = 1;
        pps.weighted_pred = draw() & 1;
        pps.weighted_bipred_idc = draw() % 3;
        for (int i = 0; i < QP_MAX_NUM + 1; i++) {
            pps.chroma_qp_table[0][i] = i;
            pps.chroma_qp_table[1][i] = i ^ 7;
        }
        init_put_bits(&w, src, 256);
        set_ue_golomb(&w, draw() % 80);
        set_ue_golomb(&w, run % 71 ? kind + 5 * (draw() & 1) : 10 + (draw() % 12));
        set_ue_golomb(&w, run % 89 ? id : 256);
        put_bits(&w, 4, number);
        if (!sps.frame_mbs_only_flag) {
            put_bits(&w, 1, field);
            if (field) put_bits(&w, 1, draw() & 1);
        } else field = 0;
        if (nal.type == H264_NAL_IDR_SLICE) set_ue_golomb_long(&w, run % 31 ? draw() % 65536 : 65536);
        if (!sps.poc_type) {
            put_bits(&w, 5, draw() & 31);
            if (pps.pic_order_present && !field) set_se_golomb(&w, (int)(draw() % 21) - 10);
        }
        if (sps.poc_type == 1 && !sps.delta_pic_order_always_zero_flag) {
            set_se_golomb(&w, (int)(draw() % 21) - 10);
            if (pps.pic_order_present && !field) set_se_golomb(&w, (int)(draw() % 21) - 10);
        }
        if (pps.redundant_pic_cnt_present) set_ue_golomb(&w, draw() % 6);
        if (kind == 1) put_bits(&w, 1, draw() & 1);
        if (kind == 0 || kind == 1 || kind == 3) {
            put_bits(&w, 1, 0);
            put_bits(&w, 1, 0);
            if (kind == 1) put_bits(&w, 1, 0);
            if ((kind != 1 && pps.weighted_pred) || (kind == 1 && pps.weighted_bipred_idc == 1)) {
                set_ue_golomb(&w, 2);
                if (sps.chroma_format_idc) set_ue_golomb(&w, 1);
                for (int j = 0; j < 1 + (kind == 1); j++) {
                    put_bits(&w, 1, 0);
                    if (sps.chroma_format_idc) put_bits(&w, 1, 0);
                }
            }
        }
        if (nal.ref_idc) {
            put_bits(&w, 1, 0);
            if (nal.type == H264_NAL_IDR_SLICE) put_bits(&w, 1, draw() & 1);
        }
        if (pps.cabac && kind != 2 && kind != 4) set_ue_golomb(&w, draw() % 4);
        set_se_golomb(&w, (int)(draw() % 68) - 34);
        if (kind == 3) put_bits(&w, 1, draw() & 1);
        if (kind >= 3) set_se_golomb(&w, (int)(draw() % 9) - 4);
        if (pps.deblocking_filter_parameters_present) {
            int mode = draw() % 4;
            set_ue_golomb(&w, mode);
            if (mode != 1) {
                set_se_golomb(&w, (int)(draw() % 15) - 7);
                set_se_golomb(&w, (int)(draw() % 15) - 7);
            }
        }
        int bits = put_bits_count(&w);
        flush_put_bits(&w);
        if (run % 4 == 0) bits = draw() % (bits + 1);
        if (run % 7 == 0) src[draw() % ((bits + 7) / 8 + 1)] ^= draw();
        memset(&a, 0, sizeof(a));
        a.h264 = &h;
        a.idr_pic_id = a.qscale = a.last_qscale_diff = a.direct_spatial_mv_pred = 67;
        memset(&a.pwt, 0x75, sizeof(a.pwt));
        memset(&a.mmco, 0x26, sizeof(a.mmco));
        init_get_bits(&a.gb, src, bits);
        b = a;
        h.slice_ctx = first ? &a : NULL;
        int old = stock_header(&h, &a, &nal);
        h.slice_ctx = first ? &b : NULL;
        int got = surface_header(&h, &b, &nal);
        if (old != got || memcmp(&a, &b, sizeof(a))) {
            size_t offset = 0;
            while (offset < sizeof(a) && ((uint8_t *)&a)[offset] == ((uint8_t *)&b)[offset]) offset++;
            fprintf(stderr, "case %d type %d field %d bits %d status %d/%d cursor %d/%d first byte %zu\n",
                    run, kind, field, bits, old, got, get_bits_count(&a.gb), get_bits_count(&b.gb), offset);
            return 1;
        }
        if (old < 0) refused++; else accepted++;
    }
    printf("%u admitted and %u refused slice headers matched stock in every slice byte and cursor\n", accepted, refused);
    return reference_maps();
}
