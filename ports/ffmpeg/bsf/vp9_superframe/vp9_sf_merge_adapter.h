/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vp9_superframe.h>

typedef struct VP9BSFContext {
    AVPacket *cache[8];
    uint8_t sizes[8 * 4];
    unsigned count;
} VP9BSFContext;

typedef struct {
    VP9BSFContext *cache;
    AVBSFContext *ctx;
    AVPacket *out;
    int error;
} SuperframeMerge;

static SuperframeMerge *merge_call(uint64_t ref)
{
    return (SuperframeMerge *)(uintptr_t)ref;
}

bool ff_vive_sf_keep(uint64_t ref, uint64_t slot)
{
    SuperframeMerge *job = merge_call(ref);
    av_packet_move_ref(job->cache->cache[slot], job->out);
    job->cache->count = slot + 1;
    return true;
}

bool ff_vive_sf_allocate(uint64_t ref, uint64_t size)
{
    SuperframeMerge *job = merge_call(ref);
    int ret = av_new_packet(job->out, size);
    if (ret < 0)
        job->error = ret;
    return ret >= 0;
}

bool ff_vive_sf_copy_payload(uint64_t ref, uint64_t slot, uint64_t offset)
{
    SuperframeMerge *job = merge_call(ref);
    const AVPacket *from = job->cache->cache[slot];
    return vive_vp9_sf_copy(from->data, from->size, job->out->data + offset,
                            job->out->size - offset);
}

bool ff_vive_sf_write_index(uint64_t ref, uint64_t count, uint64_t payload, uint64_t width)
{
    SuperframeMerge *job = merge_call(ref);
    return vive_vp9_sf_write(job->out->data, job->out->size,
                             job->cache->sizes, sizeof(job->cache->sizes), count, payload, width);
}

bool ff_vive_sf_copy_properties(uint64_t ref, uint64_t slot)
{
    SuperframeMerge *job = merge_call(ref);
    int ret = av_packet_copy_props(job->out, job->cache->cache[slot]);
    if (ret < 0)
        job->error = ret;
    return ret >= 0;
}

bool ff_vive_sf_release_slot(uint64_t ref, uint64_t slot)
{
    av_packet_unref(merge_call(ref)->cache->cache[slot]);
    return true;
}

bool ff_vive_sf_empty_cache(uint64_t ref)
{
    merge_call(ref)->cache->count = 0;
    return true;
}

bool ff_vive_sf_reject_input(uint64_t ref, uint64_t reason)
{
    SuperframeMerge *job = merge_call(ref);
    if (reason == 1) {
        av_log(job->ctx, AV_LOG_ERROR, "Mixing of superframe syntax and naked VP9 frames not supported\n");
        job->error = AVERROR(ENOSYS);
    } else {
        av_log(job->ctx, AV_LOG_ERROR, "Too many invisible frames\n");
    }
    return false;
}

static int vp9_superframe_filter(AVBSFContext *ctx, AVPacket *out)
{
    VP9BSFContext *s = ctx->priv_data;
    SuperframeMerge job = { s, ctx, out, AVERROR_INVALIDDATA };
    uint64_t waiting;
    int ret = ff_bsf_get_packet_ref(ctx, out);
    if (ret < 0)
        return ret;
    if (vive_vp9_sf_merge((uintptr_t)&job, out->data, out->size,
                          s->sizes, sizeof(s->sizes), s->count, &waiting))
        return waiting ? AVERROR(EAGAIN) : 0;
    av_packet_unref(out);
    return job.error;
}

static int vp9_superframe_init(AVBSFContext *ctx)
{
    VP9BSFContext *s = ctx->priv_data;
    for (int i = 0; i < FF_ARRAY_ELEMS(s->cache); i++)
        if (!(s->cache[i] = av_packet_alloc()))
            return AVERROR(ENOMEM);
    return 0;
}

static void vp9_superframe_flush(AVBSFContext *ctx)
{
    VP9BSFContext *s = ctx->priv_data;
    SuperframeMerge job = { .cache = s };
    vive_vp9_sf_flush((uintptr_t)&job, s->count);
}

static void vp9_superframe_close(AVBSFContext *ctx)
{
    VP9BSFContext *s = ctx->priv_data;
    for (int i = 0; i < FF_ARRAY_ELEMS(s->cache); i++)
        av_packet_free(&s->cache[i]);
}
