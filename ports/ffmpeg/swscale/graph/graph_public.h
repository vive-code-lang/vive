/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_graph.h>
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
#include <vk_graph_copy.h>
#endif
static int frame_ref(AVFrame *, const AVFrame *);

typedef struct ViveGraphRefs {
    const AVFrame *src;
    AVFrame *dst;
    AVBufferRef *held[AV_NUM_DATA_POINTERS];
} ViveGraphRefs;
typedef struct ViveGraphPublic {
    SwsContext *ctx;
    SwsInternal *s;
    const AVFrame *src, *dst;
    AVFrame *out;
    SwsFormat from, to;
} ViveGraphPublic;

bool ff_vive_sws_graph_reference(uint64_t state, uint64_t i, uint64_t *rc)
{
    ViveGraphRefs *r = (void *)(uintptr_t)state;
    AVBufferRef *ref = r->src->buf[i];
    *rc = ref && !(r->held[i] = av_buffer_ref(ref)) ? (int64_t)AVERROR(ENOMEM) : 0;
    return true;
}

bool ff_vive_sws_graph_unref(uint64_t state, uint64_t i)
{
    av_buffer_unref(&((ViveGraphRefs *)(uintptr_t)state)->held[i]);
    return true;
}

bool ff_vive_sws_graph_publish_refs(uint64_t state)
{
    ViveGraphRefs *r = (void *)(uintptr_t)state;
    memcpy(r->dst->buf, r->held, sizeof(r->held));
    memcpy(r->dst->data, r->src->data, sizeof(r->dst->data));
    memcpy(r->dst->linesize, r->src->linesize, sizeof(r->dst->linesize));
    return true;
}

#define VIVE_FRAME_BIND(name, expression) \
bool ff_vive_sws_graph_ ## name(uint64_t state, uint64_t *rc) { \
    ViveGraphPublic *r = (void *)(uintptr_t)state; *rc = (int64_t)(expression); return true; \
}
VIVE_FRAME_BIND(begin_legacy, sws_frame_start(r->ctx, r->out, r->src))
VIVE_FRAME_BIND(send_legacy, sws_send_slice(r->ctx, 0, r->src->height))
VIVE_FRAME_BIND(receive_legacy, sws_receive_slice(r->ctx, 0, r->dst->height))
VIVE_FRAME_BIND(setup_frame, sws_frame_setup(r->ctx, r->dst, r->src))
VIVE_FRAME_BIND(share_frame, frame_ref(r->out, r->src))
VIVE_FRAME_BIND(allocate_output, av_frame_get_buffer(r->out, 0))
#undef VIVE_FRAME_BIND

bool ff_vive_sws_graph_end_legacy(uint64_t state)
{
    sws_frame_end(((ViveGraphPublic *)(uintptr_t)state)->ctx);
    return true;
}

bool ff_vive_sws_graph_storage(uint64_t state, uint64_t *in, uint64_t *in_ref, uint64_t *out, uint64_t *out_ref)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    *in = r->src->data[0] != NULL; *in_ref = r->src->buf[0] != NULL;
    *out = r->dst->data[0] != NULL; *out_ref = r->dst->buf[0] != NULL;
    return true;
}

bool ff_vive_sws_graph_noop(uint64_t state, uint64_t *top, uint64_t *bottom)
{
    const SwsInternal *s = ((const ViveGraphPublic *)(uintptr_t)state)->s;
    *top = s->graph[FIELD_TOP]->noop;
    *bottom = !s->graph[FIELD_BOTTOM] || s->graph[FIELD_BOTTOM]->noop;
    return true;
}

bool ff_vive_sws_graph_render_field(uint64_t state, uint64_t field, uint64_t *rc, uint64_t *interlaced)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    SwsGraph *g = r->s->graph[field];
    int ret = ff_sws_graph_run(g, r->dst, r->src);
#if CONFIG_LIBVIVE_SWSCALE_GRAPH_VULKAN && CONFIG_VULKAN && CONFIG_UNSTABLE
    if (ret >= 0 && g->dst.hw_format == AV_PIX_FMT_VULKAN) ret = ff_vive_sws_vk_result(r->ctx);
#endif
    *rc = (int64_t)ret;
    *interlaced = g->dst.interlaced != 0;
    return true;
}

static const struct ViveGraphOption { const char *name; int max; } vive_graph_options[] = {
    {"threads", SWS_MAX_THREADS},
    {"dither", SWS_DITHER_NB - 1},
    {"alpha_blend", SWS_ALPHA_BLEND_NB - 1},
};

bool ff_vive_sws_graph_option(uint64_t state, uint64_t i, uint64_t *value, uint64_t *maximum)
{
    const SwsContext *ctx = ((const ViveGraphPublic *)(uintptr_t)state)->ctx;
    int options[] = {ctx->threads, ctx->dither, ctx->alpha_blend};
    *value = (int64_t)options[i]; *maximum = vive_graph_options[i].max;
    return true;
}

bool ff_vive_sws_graph_invalid_option(uint64_t state, uint64_t i, uint64_t value, uint64_t maximum)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    av_log(r->ctx, AV_LOG_ERROR, "'%s' (%d) out of range [0, %d]\n",
           vive_graph_options[i].name, (int)value, (int)maximum);
    return true;
}

bool ff_vive_sws_graph_frame_domain(uint64_t state, uint64_t *src_hw, uint64_t *dst_hw, uint64_t *ready)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    *src_hw = r->src->hw_frames_ctx != NULL; *dst_hw = r->dst->hw_frames_ctx != NULL;
    *ready = r->src->data[0] && r->dst->data[0];
    return true;
}

bool ff_vive_sws_graph_device_domain(uint64_t state, uint64_t *same, uint64_t *vulkan)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    const AVHWFramesContext *src = (const void *)r->src->hw_frames_ctx->data;
    const AVHWFramesContext *dst = (const void *)r->dst->hw_frames_ctx->data;
    *same = src->device_ref->data == dst->device_ref->data;
    *vulkan = ((const AVHWDeviceContext *)src->device_ref->data)->type == AV_HWDEVICE_TYPE_VULKAN;
    return true;
}

bool ff_vive_sws_graph_setup_device(uint64_t state, uint64_t *rc)
{
#if CONFIG_UNSTABLE && CONFIG_VULKAN
    ViveGraphPublic *r = (void *)(uintptr_t)state;
    const AVHWFramesContext *hw = (const void *)r->src->hw_frames_ctx->data;
    *rc = (int64_t)ff_sws_vk_init(r->ctx, hw->device_ref);
#else
    *rc = 0;
#endif
    return true;
}

bool ff_vive_sws_graph_field_formats(uint64_t state, uint64_t field, uint64_t *mismatch, uint64_t *interlaced)
{
    ViveGraphPublic *r = (void *)(uintptr_t)state;
    r->from = ff_fmt_from_frame(r->src, field); r->to = ff_fmt_from_frame(r->dst, field);
    *mismatch = !!((r->src->flags ^ r->dst->flags) & AV_FRAME_FLAG_INTERLACED);
    *interlaced = r->from.interlaced != 0;
    return true;
}

bool ff_vive_sws_graph_admit_formats(uint64_t state, uint64_t *source, uint64_t *target, uint64_t *same)
{
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    *source = !!ff_test_fmt(&r->from, 0); *target = !!ff_test_fmt(&r->to, 1);
    *same = ff_props_equal(&r->from, &r->to);
    return true;
}

bool ff_vive_sws_graph_initialize_field(uint64_t state, uint64_t field, uint64_t *rc, uint64_t *incomplete)
{
    ViveGraphPublic *r = (void *)(uintptr_t)state;
    SwsGraph **g = &r->s->graph[field];
    int ret = ff_sws_graph_reinit(r->ctx, &r->to, &r->from, field, g);
    *rc = (int64_t)ret; *incomplete = ret >= 0 && (*g)->incomplete;
    return true;
}

bool ff_vive_sws_graph_reject_field(uint64_t state, uint64_t reason, uint64_t rc)
{
    static const char *const reasons[] = {"Cannot convert interlaced to progressive frames or vice versa.\n",
        "Unsupported input", "Unsupported output", "Failed initializing scaling graph", "Incomplete scaling graph"};
    const ViveGraphPublic *r = (const void *)(uintptr_t)state;
    const SwsFormat *src = &r->from, *dst = &r->to;
    av_log(r->ctx, AV_LOG_ERROR, "%s (%s): fmt:%s csp:%s prim:%s trc:%s -> fmt:%s csp:%s prim:%s trc:%s\n",
           reasons[reason], av_err2str((int)rc), av_get_pix_fmt_name(src->format), av_color_space_name(src->csp),
           av_color_primaries_name(src->color.prim), av_color_transfer_name(src->color.trc),
           av_get_pix_fmt_name(dst->format), av_color_space_name(dst->csp),
           av_color_primaries_name(dst->color.prim), av_color_transfer_name(dst->color.trc));
    return true;
}

bool ff_vive_sws_graph_clear_field(uint64_t state, uint64_t field)
{
    ViveGraphPublic *r = (void *)(uintptr_t)state;
    ff_sws_graph_free(&r->s->graph[field]);
    return true;
}
