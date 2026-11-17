/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_x265.h>

static inline libx265Context *vx265_context(uint64_t handle)
{
    return (libx265Context *)(uintptr_t)handle;
}
bool ff_vive_x265_record_count(uint64_t handle, uint64_t *count)
{
    *count = vx265_context(handle)->nb_rd;
    return true;
}
bool ff_vive_x265_record_used(uint64_t handle, uint64_t i, uint64_t *used)
{
    *used = vx265_context(handle)->rd[i].in_use;
    return true;
}
bool ff_vive_x265_records_grow(uint64_t handle, uint64_t count, uint64_t add, uint64_t *ok)
{
    libx265Context *ctx = vx265_context(handle);
    ReorderedData *p = av_realloc_array(ctx->rd, count + add, sizeof(*p));
    *ok = !!p;
    if (p) {
        memset(p + count, 0, add * sizeof(*p));
        ctx->rd = p;
        ctx->nb_rd = count + add;
    }
    return true;
}
bool ff_vive_x265_record_claim(uint64_t handle, uint64_t i)
{
    vx265_context(handle)->rd[i].in_use = 1;
    return true;
}
bool ff_vive_x265_record_release(uint64_t handle, uint64_t i)
{
    libx265Context *ctx = vx265_context(handle);
    av_assert0(i < ctx->nb_rd);
    av_buffer_unref(&ctx->rd[i].frame_opaque_ref);
    memset(&ctx->rd[i], 0, sizeof(*ctx->rd));
    return true;
}
bool ff_vive_x265_close_state(uint64_t handle, uint64_t *open)
{
    *open = !!vx265_context(handle)->encoder;
    return true;
}
bool ff_vive_x265_free_parameters(uint64_t handle)
{
    libx265Context *ctx = vx265_context(handle);
    ctx->api->param_free(ctx->params);
    return true;
}
bool ff_vive_x265_free_sei_storage(uint64_t handle)
{
    av_freep(&vx265_context(handle)->sei_data);
    return true;
}
bool ff_vive_x265_free_records(uint64_t handle)
{
    av_freep(&vx265_context(handle)->rd);
    return true;
}
bool ff_vive_x265_close_encoder(uint64_t handle)
{
    libx265Context *ctx = vx265_context(handle);
    ctx->api->encoder_close(ctx->encoder);
    return true;
}
bool ff_vive_x265_close_dovi(uint64_t handle)
{
    ff_dovi_ctx_unref(&vx265_context(handle)->dovi);
    return true;
}
static av_cold int libx265_encode_close(AVCodecContext *av)
{
    av_assert0(vive_x265_close((uintptr_t)av->priv_data));
    return 0;
}
