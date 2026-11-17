/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct VivePublicSlice {
    SwsContext *sws;
    const uint8_t *const *src;
    const int *is;
    int y, rows;
    uint8_t *const *dst;
    const int *os;
} VivePublicSlice;

bool ff_vive_sws_public_call(uint64_t h, uint64_t first_child, uint64_t *status)
{
    VivePublicSlice *j = (VivePublicSlice *)(uintptr_t)h;
    SwsContext *s = first_child ? sws_internal(j->sws)->slice_ctx[0] : j->sws;
    *status = scale_internal(s, j->src, j->is, j->y, j->rows, j->dst, j->os, 0, s->dst_h);
    return true;
}

int attribute_align_arg sws_scale(SwsContext *s, const uint8_t *const src[], const int is[],
                                  int y, int rows, uint8_t *const dst[], const int os[])
{
    VivePublicSlice j = {s, src, is, y, rows, dst, os};
    SwsInternal *c = sws_internal(s);
    uint64_t status;
    av_assert0(vive_sws_scale_entry((uintptr_t)&j, c->is_legacy_init, c->nb_slice_ctx,
                                   AVERROR(EINVAL), &status));
    return (int)(int64_t)status;
}

typedef struct ViveSliceThread {
    SwsInternal *parent;
    SwsContext *child;
    uint8_t *out[4];
} ViveSliceThread;

bool ff_vive_sws_worker_plane(uint64_t h, uint64_t plane, uint64_t row)
{
    ViveSliceThread *j = (ViveSliceThread *)(uintptr_t)h;
    AVFrame *f = j->parent->frame_dst;
    j->out[plane] = f->data[plane] + (ptrdiff_t)row * f->linesize[plane];
    return true;
}

bool ff_vive_sws_run_worker(uint64_t h, uint64_t y, uint64_t rows, uint64_t *status)
{
    ViveSliceThread *j = (ViveSliceThread *)(uintptr_t)h;
    const AVFrame *src = j->parent->frame_src;
    *status = scale_internal(j->child, (const uint8_t *const *)src->data, src->linesize,
                             0, j->child->src_h, j->out, j->parent->frame_dst->linesize, y, rows);
    return true;
}

void ff_sws_slice_worker(void *priv, int jobnr, int threadnr, int nb_jobs, int nb_threads)
{
    SwsInternal *parent = priv;
    ViveSliceThread job = { .parent = parent, .child = parent->slice_ctx[threadnr] };
    SwsInternal *c = sws_internal(job.child);
    unsigned mask = 0;
    for (int i = 0; i < 4 && parent->frame_dst->data[i]; i++) mask |= 1U << i;
    uint64_t status;
    av_assert0(vive_sws_worker_slice((uintptr_t)&job, jobnr, nb_jobs, parent->dst_slice_start,
                                    parent->dst_slice_height, c->dst_slice_align, c->chrDstVSubSample,
                                    mask, &status));
    parent->slice_err[threadnr] = (int)(int64_t)status;
}
