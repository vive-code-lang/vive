/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_slice.c"
#include <avc_threads_adapter.h>
#include <stdio.h>

static AVCodecContext *decoder(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    c->thread_count = 1;
    c->width = c->height = 64;
    if (avcodec_open2(c, codec, NULL) < 0)
        abort();
    return c;
}

static void prepare(H264Context *h, unsigned seed, int width, int initialize)
{
    SPS *s = av_refstruct_allocz(sizeof(*s));
    PPS *p = av_refstruct_allocz(sizeof(*p));
    s->mb_width = width;
    s->mb_height = 4;
    s->frame_mbs_only_flag = 1;
    s->poc_type = 2;
    s->log2_max_frame_num = s->log2_max_poc_lsb = 4;
    s->bit_depth_luma = s->bit_depth_chroma = 8;
    s->chroma_format_idc = 1;
    s->ref_frame_count = 4;
    s->vui.sar = (AVRational){1,1};
    s->vui.matrix_coeffs = seed % 5;
    p->sps = s;
    h->ps.pps_list[0] = p;
    h->ps.sps_list[0] = s;
    h->ps.sps_list[3] = av_refstruct_ref(s);
    h->ps.pps_list[7] = av_refstruct_ref(p);
    if (initialize) {
        h->slice_ctx[0].pps_id = 0;
        if (h264_init_ps(h, h->slice_ctx, 1) < 0)
            abort();
    }
    h->is_avc = seed & 1;
    h->nal_length_size = seed % 4 + 1;
    h->x264_build = seed % 200;
    h->width_from_caller = seed % 25;
    h->height_from_caller = seed % 29;
    h->sei.common.unregistered.x264_build = 155 + (int)(seed % 9);
    h->poc_offset = seed * 3;
    h->next_outputed_poc = (int)seed - 225;
    h->frame_recovered = seed % 4;
    h->recovery_frame = seed % 9;
    h->non_gray = seed & 1;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(h->block_offset); i++)
        h->block_offset[i] = seed + i * 93;
    for (size_t i = 0; i < FF_ARRAY_ELEMS(h->last_pocs); i++)
        h->last_pocs[i] = (int)seed - 7 * (int)i;
}

static int location(const H264Picture *p, const H264Context *dst, const H264Context *src)
{
    if (!p) return -1;
    for (size_t i = 0; i < H264_MAX_PICTURE_COUNT; i++) {
        if (p == &dst->DPB[i]) return i;
        if (p == &src->DPB[i]) return 1000+i;
    }
    if (p == &dst->cur_pic) return 2000;
    if (p == &src->cur_pic) return 2001;
    if (p == &dst->last_pic_for_ec) return 2002;
    if (p == &src->last_pic_for_ec) return 2003;
    abort();
}

typedef struct ThreadState {
    int scalars[42], map[2+32+32+H264_MAX_DPB_FRAMES+2], pocs[H264_MAX_DPB_FRAMES];
    int pictures[H264_MAX_PICTURE_COUNT][5], offsets[96];
    int user[4];
    H264POCContext poc;
} ThreadState;

static ThreadState run(unsigned k, int checked)
{
    AVCodecContext *src = decoder(), *dst = decoder();
    H264Context *a = src->priv_data, *b = dst->priv_data;
    int init_src = k % 7 != 0, init_dst = k % 4 != 0;
    prepare(a, k, 4, init_src);
    prepare(b, k + (k % 3 != 0), 4 + (k & 1), init_dst);
    if (init_src && k % 6 != 0) {
        a->picture_structure = PICT_FRAME;
        for (int i = 0; i < 3; i++) {
            a->poc.frame_num = i;
            if (h264_frame_start(a) < 0)
                abort();
            a->cur_pic_ptr->reference = PICT_FRAME;
        }
        a->droppable = !!(k & 1);
        a->short_ref[0] = &a->DPB[0];
        a->short_ref_count = 1;
        a->long_ref[31] = &a->cur_pic;
        a->short_ref[31] = &a->last_pic_for_ec;
        a->delayed_pic[0] = &a->DPB[1];
        a->next_output_pic = &a->DPB[1];
    }
    if (k % 13 == 0)
        a->ps.sps = NULL;
    if (k % 11 == 0)
        av_max_alloc(128);
    AVCodecContext *from = k % 17 == 0 ? dst : src;
    int rc = checked ? avc_update_thread(dst, from) : ff_h264_update_thread_context(dst, from);
    av_max_alloc(SIZE_MAX);
    ThreadState o = {.scalars = {rc, b->width, b->height, b->mb_width, b->mb_height, b->mb_stride,
        b->context_initialized, b->x264_build, b->width_from_caller, b->height_from_caller, b->first_field,
        b->picture_structure, b->droppable, b->is_avc, b->nal_length_size, b->poc_offset, b->mmco_reset,
        b->frame_recovered, b->recovery_frame, b->non_gray, b->sei.common.unregistered.x264_build,
        b->ps.sps == a->ps.sps, b->ps.pps == a->ps.pps, b->ps.pps_list[7] == a->ps.pps_list[7],
        b->ps.sps_list[3] == a->ps.sps_list[3], b->next_outputed_poc, b->short_ref_count, b->long_ref_count},
        .poc = b->poc};
    int j = 0;
    o.map[j++] = location(b->cur_pic_ptr, b, a);
    o.map[j++] = location(b->next_output_pic, b, a);
    for (int i = 0; i < FF_ARRAY_ELEMS(b->short_ref); i++) o.map[j++] = location(b->short_ref[i], b, a);
    for (int i = 0; i < FF_ARRAY_ELEMS(b->long_ref); i++) o.map[j++] = location(b->long_ref[i], b, a);
    for (int i = 0; i < FF_ARRAY_ELEMS(b->delayed_pic); i++) o.map[j++] = location(b->delayed_pic[i], b, a);
    for (int i = 0; i < H264_MAX_PICTURE_COUNT; i++) {
        const H264Picture *p = &b->DPB[i], *q = &a->DPB[i];
        o.pictures[i][0] = p->reference;
        o.pictures[i][1] = p->frame_num;
        o.pictures[i][2] = !!p->f->buf[0];
        o.pictures[i][3] = p->f->data[0] == q->f->data[0];
        o.pictures[i][4] = p->pps == q->pps;
    }
    memcpy(o.pocs, b->last_pocs, sizeof(o.pocs));
    memcpy(o.offsets, b->block_offset, sizeof(o.offsets));
    a->is_avc = !b->is_avc;
    a->nal_length_size = 1+(b->nal_length_size%4);
    o.user[0] = checked ? avc_update_user(dst, src) : ff_h264_update_thread_context_for_user(dst, src);
    o.user[1] = b->is_avc;
    o.user[2] = b->nal_length_size;
    o.user[3] = b->poc_offset;
    avcodec_free_context(&dst);
    avcodec_free_context(&src);
    return o;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned k = 0; k < 384; k++) {
        ThreadState stock = run(k, 0), candidate = run(k, 1);
        if (memcmp(&stock, &candidate, sizeof(stock))) {
            fprintf(stderr, "AVC thread handoff mismatch %u (rc %d/%d)\n", k, stock.scalars[0], candidate.scalars[0]);
            return 1;
        }
    }
    puts("384 frame-thread transfers matched, including DPB and shared parameter-set identities, allocation errors and self-copy");
}
