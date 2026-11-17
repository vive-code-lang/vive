/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_sws_frame.h>

typedef struct ViveSwsReceive {
    SwsContext *sws;
    uint8_t *planes[4];
} ViveSwsReceive;

static SwsInternal *sws_frame_ctx(uint64_t h) { return (SwsInternal *)(uintptr_t)h; }
static AVFrame *sws_frame_arg(uint64_t h) { return (AVFrame *)(uintptr_t)h; }

bool ff_vive_sws_retain_source(uint64_t h, uint64_t f, uint64_t *status)
{
    *status = av_frame_ref(sws_frame_ctx(h)->frame_src, sws_frame_arg(f));
    return true;
}

bool ff_vive_sws_has_output(uint64_t f, uint64_t *allocated)
{
    *allocated = sws_frame_arg(f)->buf[0] != NULL;
    return true;
}

bool ff_vive_sws_allocate_output(uint64_t h, uint64_t f, uint64_t *status)
{
    const SwsContext *s = &sws_frame_ctx(h)->opts;
    AVFrame *dst = sws_frame_arg(f);
    dst->width = s->dst_w;
    dst->height = s->dst_h;
    dst->format = s->dst_format;
    *status = av_frame_get_buffer(dst, 0);
    return true;
}

bool ff_vive_sws_retain_output(uint64_t h, uint64_t f, uint64_t *status)
{
    *status = av_frame_ref(sws_frame_ctx(h)->frame_dst, sws_frame_arg(f));
    return true;
}

bool ff_vive_sws_unref_output(uint64_t f)
{
    av_frame_unref(sws_frame_arg(f));
    return true;
}

bool ff_vive_sws_release_retained(uint64_t h, uint64_t out)
{
    SwsInternal *c = sws_frame_ctx(h);
    av_frame_unref(out ? c->frame_dst : c->frame_src);
    return true;
}

bool ff_vive_sws_clear_ranges(uint64_t h)
{
    sws_frame_ctx(h)->src_ranges.nb_ranges = 0;
    return true;
}

bool ff_vive_sws_frame_ranges(uint64_t h, uint64_t *list, uint64_t *count)
{
    RangeList *ranges = &sws_frame_ctx(h)->src_ranges;
    *list = (uintptr_t)ranges;
    *count = ranges->nb_ranges;
    return true;
}

bool ff_vive_sws_bad_alignment(uint64_t h, uint64_t start, uint64_t height, uint64_t align)
{
    av_log(sws_frame_ctx(h), AV_LOG_ERROR, "Incorrectly aligned output: %u/%u not multiples of %u\n",
           (unsigned)start, (unsigned)height, (unsigned)align);
    return true;
}

bool ff_vive_sws_run_jobs(uint64_t h, uint64_t start, uint64_t height, uint64_t n)
{
    SwsInternal *c = sws_frame_ctx(h);
    c->dst_slice_start = start;
    c->dst_slice_height = height;
    avpriv_slicethread_execute(c->slicethread, n, 0);
    return true;
}

bool ff_vive_sws_job_error(uint64_t h, uint64_t i, uint64_t *status)
{
    *status = sws_frame_ctx(h)->slice_err[i];
    return true;
}

bool ff_vive_sws_reset_errors(uint64_t h, uint64_t n)
{
    SwsInternal *c = sws_frame_ctx(h);
    memset(c->slice_err, 0, n * sizeof(*c->slice_err));
    return true;
}

bool ff_vive_sws_output_plane(uint64_t h, uint64_t p, uint64_t row)
{
    ViveSwsReceive *j = (ViveSwsReceive *)(uintptr_t)h;
    AVFrame *dst = sws_internal(j->sws)->frame_dst;
    j->planes[p] = FF_PTR_ADD(dst->data[p], (ptrdiff_t)row * dst->linesize[p]);
    return true;
}

bool ff_vive_sws_run_slice(uint64_t h, uint64_t start, uint64_t height, uint64_t *status)
{
    ViveSwsReceive *j = (ViveSwsReceive *)(uintptr_t)h;
    SwsInternal *c = sws_internal(j->sws);
    *status = scale_internal(j->sws, (const uint8_t *const *)c->frame_src->data,
                             c->frame_src->linesize, 0, j->sws->src_h,
                             j->planes, c->frame_dst->linesize, start, height);
    return true;
}

void sws_frame_end(SwsContext *sws)
{
    SwsInternal *c = sws_internal(sws);
    av_assert0(vive_sws_frame_end((uintptr_t)c, c->is_legacy_init));
}

int sws_frame_start(SwsContext *sws, AVFrame *dst, const AVFrame *src)
{
    SwsInternal *c = sws_internal(sws);
    uint64_t ret;
    av_assert0(vive_sws_frame_start((uintptr_t)c, (uintptr_t)dst, (uintptr_t)src,
                                   c->is_legacy_init, AVERROR(EINVAL), &ret));
    return (int)(int64_t)ret;
}

int sws_send_slice(SwsContext *sws, unsigned start, unsigned height)
{
    SwsInternal *c = sws_internal(sws);
    uint64_t ret;
    av_assert0(vive_sws_frame_send((uintptr_t)c, c->is_legacy_init, start, height,
                                  AVERROR(EINVAL), AVERROR(ENOMEM), &ret));
    return (int)(int64_t)ret;
}

unsigned sws_receive_slice_alignment(const SwsContext *sws)
{
    SwsInternal *c = sws_internal(sws);
    unsigned child = c->slice_ctx ? sws_internal(c->slice_ctx[0])->dst_slice_align : 0;
    uint64_t alignment;
    av_assert0(vive_sws_frame_alignment(c->dst_slice_align, c->slice_ctx != NULL, child, &alignment));
    return alignment;
}

int sws_receive_slice(SwsContext *sws, unsigned start, unsigned height)
{
    SwsInternal *c = sws_internal(sws);
    ViveSwsReceive job = { .sws = sws };
    uint64_t ret;
    av_assert0(vive_sws_frame_receive((uintptr_t)&job, (uintptr_t)c, c->is_legacy_init,
                                     start, height, sws->src_h, sws->dst_h, c->chrDstVSubSample,
                                     sws_receive_slice_alignment(sws), c->slicethread != NULL,
                                     c->nb_slice_ctx, c->slicethread && c->slice_ctx[0]->dither == SWS_DITHER_ED,
                                     AVERROR(EINVAL), AVERROR(EAGAIN), &ret));
    return (int)(int64_t)ret;
}
