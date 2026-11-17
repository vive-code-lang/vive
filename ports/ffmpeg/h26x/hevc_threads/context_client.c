/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include "libavcodec/codec_internal.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/progressframe.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

/* Invoke the registered callback directly so allocator refusal occurs at a
 * known point in replication, after public avcodec_open2 has initialized the
 * two contexts. All frame, grain and SEI buffers here are genuine references. */
static AVCodecContext *open_context(const AVCodec *codec)
{
    AVCodecContext *c = avcodec_alloc_context3(codec);
    if (!c)
        return NULL;
    c->thread_count = 1;
    if (avcodec_open2(c, codec, NULL) < 0)
        avcodec_free_context(&c);
    return c;
}

static int seed_picture(AVCodecContext *c)
{
    HEVCContext *s = c->priv_data;
    HEVCFrame *f = &s->layers[0].DPB[3];
    if (ff_progress_frame_alloc(c, &f->tf) < 0)
        return 0;
    f->frame_grain->width = 16;
    f->frame_grain->height = 16;
    f->frame_grain->format = AV_PIX_FMT_GRAY8;
    if (av_frame_get_buffer(f->frame_grain, 0) < 0)
        return 0;
    f->pps = av_refstruct_allocz(sizeof(*f->pps));
    f->tab_mvf = av_refstruct_allocz(sizeof(*f->tab_mvf));
    f->rpl_tab = av_refstruct_allocz(sizeof(*f->rpl_tab));
    f->rpl = av_refstruct_allocz(sizeof(*f->rpl));
    if (!f->pps || !f->tab_mvf || !f->rpl_tab || !f->rpl)
        return 0;
    f->needs_fg = 1; f->poc = -11; f->flags = HEVC_FRAME_FLAG_SHORT_REF;
    f->ctb_count = 1; f->nb_rpl_elems = 1; f->base_layer_frame = -1;
    return 1;
}

static int copy(const FFCodec *codec, AVCodecContext *dst, AVCodecContext *src, int refuse)
{
    if (refuse)
        av_max_alloc(1);
    int ret = codec->update_thread_context(dst, src);
    if (refuse)
        av_max_alloc(INT_MAX);
    return ret;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_HEVC);
    const FFCodec *operations = ffcodec(codec);
    AVCodecContext *src = open_context(codec), *dst = open_context(codec);
    AVCodecContext *fresh = avcodec_alloc_context3(codec);
    int result = 1;
    if (!src || !dst || !fresh || !operations->update_thread_context)
        goto done;
    av_max_alloc(1);
    int ret = operations->init(fresh);
    av_max_alloc(INT_MAX);
    HEVCContext *partial = fresh->priv_data;
    printf("init refusal %d bound %d workers %u fifo %d\n", ret, partial->avctx == fresh,
           partial->nb_local_ctx, !!partial->output_fifo);
    if (ret != AVERROR(ENOMEM) || partial->avctx != fresh || partial->local_ctx ||
        partial->nb_local_ctx || partial->output_fifo || operations->close(fresh))
        goto done;
    HEVCContext *s = src->priv_data, *d = dst->priv_data;
    HEVCFrame *old = &d->layers[0].DPB[3], *new_frame = &s->layers[0].DPB[3];
    int first_views[] = { 3, 8 }, second_views[] = { 8, 3 };
    av_freep(&s->view_ids);
    s->view_ids = av_memdup(first_views, sizeof(first_views));
    av_freep(&d->view_ids);
    d->view_ids = av_memdup(second_views, sizeof(second_views));
    if (!s->view_ids || !d->view_ids)
        goto done;
    s->nb_view_ids = d->nb_view_ids = 2;
    s->poc_tid0 = -17; d->recovery_poc = 55; s->recovery_poc = -23;

    ret = copy(operations, dst, src, 1);
    printf("view refusal %d count %u released %d POC %d recovery %d\n", ret,
           d->nb_view_ids, !d->view_ids, d->poc_tid0, d->recovery_poc);
    if (ret != AVERROR(ENOMEM) || d->nb_view_ids || d->view_ids || d->poc_tid0 != -17 || d->recovery_poc != 55)
        goto done;
    if (copy(operations, dst, src, 0) < 0 || d->nb_view_ids != 2 ||
        memcmp(d->view_ids, first_views, sizeof(first_views)))
        goto done;
    int *retained = d->view_ids;
    if (copy(operations, dst, src, 1) || d->view_ids != retained)
        goto done;
    puts("equal views reused");

    s->rpu_buf = av_buffer_alloc(5);
    if (!s->rpu_buf)
        goto done;
    d->recovery_poc = 91;
    ret = copy(operations, dst, src, 1);
    printf("RPU refusal %d allocated %d recovery %d\n", ret, !!d->rpu_buf, d->recovery_poc);
    if (ret != AVERROR(ENOMEM) || d->rpu_buf || d->recovery_poc != 91)
        goto done;
    if (!seed_picture(src))
        goto done;
    ret = copy(operations, dst, src, 1);
    printf("grain refusal %d picture %d grain %d retained %d\n", ret, !!old->f,
           old->needs_fg, !!old->pps);
    if (ret != AVERROR(ENOMEM) || old->f || old->needs_fg || old->pps)
        goto done;
    if (copy(operations, dst, src, 0) || old->f != new_frame->f ||
        old->pps != new_frame->pps || old->rpl != new_frame->rpl || !old->needs_fg ||
        old->frame_grain->data[0] != new_frame->frame_grain->data[0] ||
        d->rpu_buf->data != s->rpu_buf->data || d->recovery_poc != -23)
        goto done;
    printf("picture %d flags %d shared grain and RPU\n", old->poc, old->flags);
    d->eos = 0;
    avcodec_flush_buffers(dst);
    printf("flush EOS %d picture %d RPU %d source picture %d\n", d->eos, !!old->f,
           !!d->rpu_buf, !!new_frame->f);
    result = !d->eos || old->f || d->rpu_buf || !new_frame->f;
done:
    avcodec_free_context(&fresh);
    avcodec_free_context(&dst);
    avcodec_free_context(&src);
    return result;
}
