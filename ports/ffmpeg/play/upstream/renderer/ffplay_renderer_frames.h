/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay_renderer.c. */
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"
#include <vive_ffplay_renderer.h>
#include <ffplay_renderer_abi.h>

typedef struct VkFrameJob {
    RendererContext *ctx;
    AVFrame *frame;
    RenderParams *params;
    struct pl_swapchain_frame swap;
    struct pl_frame image, target;
    struct pl_render_params render;
} VkFrameJob;

static VkFrameJob *vframe(uint64_t job) { return (void *)(uintptr_t)job; }
static AVBufferRef *pool_ref(uint64_t ref) { return (void *)(uintptr_t)ref; }
static AVHWFramesContext *pool_context(uint64_t ref) { return (void *)pool_ref(ref)->data; }

bool ffplay_vk_input_frame(uint64_t job, uint64_t *hardware, uint64_t *format, uint64_t *vk,
                           uint64_t *cuda, uint64_t *width, uint64_t *height)
{
    const AVFrame *f = vframe(job)->frame;
    *hardware = f->hw_frames_ctx != NULL; *format = (int64_t)f->format;
    *vk = AV_PIX_FMT_VULKAN; *cuda = AV_PIX_FMT_CUDA; *width = (int64_t)f->width; *height = (int64_t)f->height;
    return true;
}
bool ffplay_vk_source_sw(uint64_t job, uint64_t *format)
{
    *format = (int64_t)((AVHWFramesContext *)vframe(job)->frame->hw_frames_ctx->data)->sw_format;
    return true;
}
bool ffplay_vk_cached(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *format)
{
    AVBufferRef *ref = vframe(job)->ctx->hw_frame_ref;
    if (!ref) return false;
    const AVHWFramesContext *f = (void *)ref->data;
    *width = (int64_t)f->width; *height = (int64_t)f->height; *format = (int64_t)f->sw_format;
    return true;
}
bool ffplay_vk_discard_cache(uint64_t job)
{
    RendererContext *ctx = vframe(job)->ctx;
    av_buffer_unref(&ctx->hw_frame_ref);
    av_freep(&ctx->transfer_formats);
    return true;
}
bool ffplay_vk_have_constraints(uint64_t job) { return vframe(job)->ctx->constraints != NULL; }
bool ffplay_vk_constraints(uint64_t job)
{
    RendererContext *ctx = vframe(job)->ctx;
    ctx->constraints = av_hwdevice_get_hwframe_constraints(ctx->hw_device_ref, NULL);
    return ctx->constraints != NULL;
}
bool ffplay_vk_limits(uint64_t job, uint64_t *minw, uint64_t *minh, uint64_t *maxw, uint64_t *maxh)
{
    const AVHWFramesConstraints *c = vframe(job)->ctx->constraints;
    *minw = (int64_t)c->min_width; *minh = (int64_t)c->min_height;
    *maxw = (int64_t)c->max_width; *maxh = (int64_t)c->max_height;
    return true;
}
static const enum AVPixelFormat *format_list(uint64_t job, uint64_t transfer)
{
    RendererContext *ctx = vframe(job)->ctx;
    return transfer ? ctx->transfer_formats : ctx->constraints->valid_sw_formats;
}
bool ffplay_vk_formats(uint64_t job, uint64_t transfer) { return format_list(job, transfer) != NULL; }
bool ffplay_vk_format_at(uint64_t job, uint64_t transfer, uint64_t i, uint64_t *format)
{
    *format = (int64_t)format_list(job, transfer)[i];
    return true;
}
bool ffplay_vk_new_pool(uint64_t job, uint64_t *ref)
{
    *ref = (uintptr_t)av_hwframe_ctx_alloc(vframe(job)->ctx->hw_device_ref);
    return true;
}
bool ffplay_vk_specify_pool(uint64_t job, uint64_t ref, uint64_t format, uint64_t w, uint64_t h)
{
    AVHWFramesContext *ctx = pool_context(ref);
    ctx->format = AV_PIX_FMT_VULKAN; ctx->sw_format = (enum AVPixelFormat)format;
    ctx->width = (int)w; ctx->height = (int)h;
    return true;
}
bool ffplay_vk_single_plane(uint64_t ref)
{
    AVVulkanFramesContext *vk = pool_context(ref)->hwctx;
    vk->flags = AV_VK_FRAME_FLAG_DISABLE_MULTIPLANE;
    return true;
}
bool ffplay_vk_init_pool(uint64_t ref, uint64_t *code) { *code = (int64_t)av_hwframe_ctx_init(pool_ref(ref)); return true; }
bool ffplay_vk_pool_error(uint64_t job, uint64_t code)
{
    av_log(vframe(job)->ctx, AV_LOG_ERROR, "Create hwframe context failed, %s\n", av_err2str((int)code));
    return true;
}
bool ffplay_vk_drop_pool(uint64_t ref)
{
    AVBufferRef *owned = pool_ref(ref);
    av_buffer_unref(&owned);
    return true;
}
bool ffplay_vk_publish_pool(uint64_t job, uint64_t ref) { vframe(job)->ctx->hw_frame_ref = pool_ref(ref); return true; }
bool ffplay_vk_query_transfers(uint64_t job)
{
    RendererContext *ctx = vframe(job)->ctx;
    av_hwframe_transfer_get_formats(ctx->hw_frame_ref, AV_HWFRAME_TRANSFER_DIRECTION_TO, &ctx->transfer_formats, 0);
    return true;
}
bool ffplay_vk_have_pool(uint64_t job) { return vframe(job)->ctx->hw_frame_ref != NULL; }
bool ffplay_vk_reset_output(uint64_t job) { av_frame_unref(vframe(job)->ctx->vk_frame); return true; }
bool ffplay_vk_attach_pool(uint64_t job)
{
    RendererContext *c = vframe(job)->ctx;
    c->vk_frame->hw_frames_ctx = av_buffer_ref(c->hw_frame_ref);
    c->vk_frame->format = AV_PIX_FMT_VULKAN;
    return true;
}
bool ffplay_vk_map_input(uint64_t job, uint64_t *code)
{
    VkFrameJob *f = vframe(job);
    *code = (int64_t)av_hwframe_map(f->ctx->vk_frame, f->frame, 0);
    return true;
}
bool ffplay_vk_map_error(uint64_t code) { av_log(NULL, AV_LOG_FATAL, "Map frame failed: %s\n", av_err2str((int)code)); return true; }
bool ffplay_vk_request_buffer(uint64_t job)
{
    RendererContext *c = vframe(job)->ctx;
    av_hwframe_get_buffer(c->hw_frame_ref, c->vk_frame, 0);
    return true;
}
bool ffplay_vk_transfer_input(uint64_t job, uint64_t *code)
{
    VkFrameJob *f = vframe(job);
    *code = (int64_t)av_hwframe_transfer_data(f->ctx->vk_frame, f->frame, 1);
    return true;
}
bool ffplay_vk_transfer_error(uint64_t code) { av_log(NULL, AV_LOG_FATAL, "Transfer frame failed: %s\n", av_err2str((int)code)); return true; }
bool ffplay_vk_properties(uint64_t job, uint64_t *code)
{
    VkFrameJob *f = vframe(job);
    *code = (int64_t)av_frame_copy_props(f->ctx->vk_frame, f->frame);
    return true;
}
bool ffplay_vk_release_input(uint64_t job) { av_frame_unref(vframe(job)->frame); return true; }
bool ffplay_vk_move_output(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    av_frame_move_ref(f->frame, f->ctx->vk_frame);
    return true;
}
bool ffplay_vk_map_picture(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    return pl_map_avframe_ex(f->ctx->placebo_vulkan->gpu, &f->image, pl_avframe_params(.frame=f->frame, .tex=f->ctx->tex));
}
bool ffplay_vk_failed_map_picture(void) { av_log(NULL, AV_LOG_ERROR, "pl_map_avframe_ex failed\n"); return true; }
bool ffplay_vk_hint(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    struct pl_color_space hint = {0};
    pl_color_space_from_avframe(&hint, f->frame);
    pl_swapchain_colorspace_hint(f->ctx->swapchain, &hint);
    return true;
}
bool ffplay_vk_start_swap(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    return pl_swapchain_start_frame(f->ctx->swapchain, &f->swap);
}
bool ffplay_vk_failed_swap(void) { av_log(NULL, AV_LOG_ERROR, "start frame failed\n"); return true; }
bool ffplay_vk_target(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    pl_frame_from_swapchain(&f->target, &f->swap);
    return true;
}
bool ffplay_vk_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *kind, uint64_t *side)
{
    const RenderParams *p = vframe(job)->params;
    *x = (int64_t)p->target_rect.x; *y = (int64_t)p->target_rect.y;
    *w = (int64_t)p->target_rect.w; *h = (int64_t)p->target_rect.h;
    *kind = p->video_background_type; *side = VIDEO_BACKGROUND_TILE_SIZE;
    return true;
}
bool ffplay_vk_crop(uint64_t job, uint64_t x0, uint64_t y0, uint64_t x1, uint64_t y1)
{
    vframe(job)->target.crop = (pl_rect2df){.x0=av_int2float(x0), .y0=av_int2float(y0),
        .x1=av_int2float(x1), .y1=av_int2float(y1)};
    return true;
}
bool ffplay_vk_tiles(uint64_t job, uint64_t side)
{
    VkFrameJob *f = vframe(job);
    f->render.background = PL_CLEAR_TILES; f->render.tile_size = (int)side;
    return true;
}
bool ffplay_vk_color(uint64_t job, uint64_t *value)
{
    const uint8_t *p = vframe(job)->params->video_background_color;
    *value = (uint64_t)p[0] | (uint64_t)p[1] << 8 | (uint64_t)p[2] << 16 | (uint64_t)p[3] << 24;
    return true;
}
bool ffplay_vk_set_color(uint64_t job, uint64_t r, uint64_t g, uint64_t b, uint64_t a)
{
    struct pl_render_params *p = &vframe(job)->render;
    p->background = PL_CLEAR_COLOR;
    p->background_color[0] = av_int2float(r); p->background_color[1] = av_int2float(g);
    p->background_color[2] = av_int2float(b); p->background_transparency = av_int2float(a);
    return true;
}
bool ffplay_vk_no_alpha(uint64_t job) { vframe(job)->image.repr.alpha = PL_ALPHA_NONE; return true; }
bool ffplay_vk_render(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    return pl_render_image(f->ctx->renderer, &f->image, &f->target, &f->render);
}
bool ffplay_vk_failed_render(void) { av_log(NULL, AV_LOG_ERROR, "pl_render_image failed\n"); return true; }
bool ffplay_vk_submit(uint64_t job) { return pl_swapchain_submit_frame(vframe(job)->ctx->swapchain); }
bool ffplay_vk_failed_submit(void) { av_log(NULL, AV_LOG_ERROR, "pl_swapchain_submit_frame failed\n"); return true; }
bool ffplay_vk_swap_buffers(uint64_t job) { pl_swapchain_swap_buffers(vframe(job)->ctx->swapchain); return true; }
bool ffplay_vk_unmap_picture(uint64_t job)
{
    VkFrameJob *f = vframe(job);
    pl_unmap_avframe(f->ctx->placebo_vulkan->gpu, &f->image);
    return true;
}
bool ffplay_vk_resize_swap(uint64_t renderer, uint64_t width, uint64_t height)
{
    RendererContext *ctx = (void *)(uintptr_t)renderer;
    int w = (int)width, h = (int)height;
    return pl_swapchain_resize(ctx->swapchain, &w, &h);
}

static int display(VkRenderer *r, AVFrame *frame, RenderParams *params)
{
    VkFrameJob f = { .ctx = (RendererContext *)r, .frame = frame, .params = params,
                     .render = pl_render_default_params };
    uint64_t result;
    av_assert0(vive_play_vk_display((uintptr_t)&f, (int64_t)AVERROR(ENOMEM), (int64_t)AVERROR(ENOSYS),
                                    (int64_t)AVERROR_EXTERNAL, &result));
    return (int)result;
}
static int resize(VkRenderer *r, int width, int height)
{
    uint64_t result;
    av_assert0(vive_play_vk_resize((uintptr_t)r, (int64_t)width, (int64_t)height, (int64_t)AVERROR_EXTERNAL, &result));
    return (int)result;
}
