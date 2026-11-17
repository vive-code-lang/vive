/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test actual AVCodec buffers, reference identities and complementary fields. */
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_slice.c"
#include <avc_field_adapter.h>
#include <stdio.h>

typedef struct Allocation {
    int calls, fail;
} Allocation;

static int get_buffer(AVCodecContext *c, AVFrame *frame, int flags)
{
    Allocation *a = c->opaque;
    if (++a->calls == a->fail)
        return AVERROR(ENOMEM);
    return avcodec_default_get_buffer2(c, frame, flags);
}

typedef struct View {
    int rc, fields[44], poc_history[H264_MAX_DPB_FRAMES], short_refs[32];
    int picture[H264_MAX_PICTURE_COUNT][9];
    uint16_t map[128];
} View;

static void snapshot(View *v, H264Context *h, int rc)
{
    *v = (View){ .rc = rc, .fields = {
        h->droppable, h->picture_structure, h->first_field, h->missing_fields, h->poc.frame_num,
        h->poc.prev_frame_num, h->poc.poc_lsb, h->poc_offset, h->nb_mmco, h->explicit_ref_marking,
        h->picture_idr, h->valid_recovery_point, h->recovery_frame, h->frame_recovered, h->mmco_reset,
        h->next_outputed_poc, h->short_ref_count, h->long_ref_count, h->avctx->has_b_frames,
        h->cur_pic_ptr ? h->cur_pic_ptr - h->DPB : -1,
        h->next_output_pic ? h->next_output_pic - h->DPB : -1 }};
    memcpy(v->poc_history, h->last_pocs, sizeof(v->poc_history));
    for (int i = 0; i < h->short_ref_count; i++)
        v->short_refs[i] = h->short_ref[i] - h->DPB;
    for (int i = 0; i < H264_MAX_PICTURE_COUNT; i++) {
        const H264Picture *p = &h->DPB[i];
        int a[] = {p->reference, p->frame_num, p->field_picture, p->invalid_gap, p->gray,
                   p->recovered, p->poc, p->field_poc[0], p->field_poc[1]};
        memcpy(v->picture[i], a, sizeof(a));
    }
    if (h->slice_table) {
        int count = h->mb_height * h->mb_stride;
        if (count > FF_ARRAY_ELEMS(v->map))
            abort();
        memcpy(v->map, h->slice_table, count * sizeof(*h->slice_table));
    }
}

static void run(unsigned k, int checked, View *trace)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    int field = k % 3;
    Allocation alloc = { .fail = k % 11 == 0 ? (int)(k % 4) + 1 : -1 };
    c->thread_count = 1;
    c->opaque = &alloc;
    c->get_buffer2 = get_buffer;
    c->width = 64;
    c->height = 64;
    if (avcodec_open2(c, codec, NULL) < 0)
        abort();
    H264Context *h = c->priv_data;
    SPS s = { .mb_width = 4, .mb_height = 4, .frame_mbs_only_flag = !field, .mb_aff = field == 2,
              .poc_type = 2, .log2_max_frame_num = 4, .log2_max_poc_lsb = 4,
              .bit_depth_luma = 8, .bit_depth_chroma = 8, .chroma_format_idc = 1,
              .ref_frame_count = 1 + k % 4, .gaps_in_frame_num_allowed_flag = k & 1,
              .num_reorder_frames = k % 3, .bitstream_restriction_flag = k % 5 == 0 };
    s.vui.sar = (AVRational){1,1};
    PPS *pps = av_refstruct_allocz(sizeof(*pps));
    if (!pps)
        abort();
    pps->sps = &s;
    h->ps.pps_list[0] = pps;
    H264SliceContext *sl = &h->slice_ctx[0];
    sl->pps_id = 0;
    for (unsigned step = 0; step < 4; step++) {
        H2645NAL nal = { .type = step ? H264_NAL_SLICE : H264_NAL_IDR_SLICE,
                        .ref_idc = (k % 5 == 0 && step == 1) ? 0 : 3 };
        sl->slice_type = sl->slice_type_nos = step ? AV_PICTURE_TYPE_P : AV_PICTURE_TYPE_I;
        if (field) {
            int half = (step + (field == 2)) & 1;
            if (k & 4 && step == 1)
                half ^= 1;
            sl->picture_structure = half ? PICT_BOTTOM_FIELD : PICT_TOP_FIELD;
        } else {
            sl->picture_structure = PICT_FRAME;
        }
        sl->frame_num = (k / 7 % 16 + (field ? step / 2 : step)) % 16;
        if (step && k & 8)
            sl->frame_num = (sl->frame_num + 5) % 16;
        sl->poc_lsb = sl->frame_num * 2;
        sl->idr_pic_id = k % 9;
        h->sei.recovery_point.recovery_frame_cnt = k % 4 == 0 ? (int)(k % 5) : -1;
        h->picture_intra_only = k % 7 == 0;
        if (h->slice_table)
            for (int i = 0; i < h->mb_height * h->mb_stride; i++)
                h->slice_table[i] = 73 + i;
        int rc = checked ? avc_field_decode(h, sl, &nal, 1) : h264_field_start(h, sl, &nal, 1);
        snapshot(&trace[step], h, rc);
        if (rc < 0)
            break;
        if (!field || (step & 1)) {
            if (nal.ref_idc)
                ff_h264_execute_ref_pic_marking(h);
            h->poc.prev_frame_num = h->poc.frame_num;
            h->poc.prev_frame_num_offset = h->poc.frame_num_offset;
        }
    }
    avcodec_free_context(&c);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned k = 0; k < 480; k++) {
        View stock[4] = {0}, candidate[4] = {0};
        run(k, 0, stock);
        run(k, 1, candidate);
        for (int i = 0; i < 4; i++)
            if (memcmp(stock+i, candidate+i, sizeof(*stock))) {
                fprintf(stderr, "field mismatch case %u step %d, rc %d/%d\n", k, i, stock[i].rc, candidate[i].rc);
                return 1;
            }
    }
    puts("480 frame and complementary-field histories matched, including denied picture buffers");
}
