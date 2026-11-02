/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_extractplanes.h"
#include "libavutil/buffer_internal.h"
#define VIVE_PLANE_ROWS vive_extract_rows_within
#include "vive_filter_planes.h"

static int config_output(AVFilterLink *link);

bool ff_vive_extract_candidate(uint64_t raw, uint64_t i, uint64_t *depth, uint64_t *be)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(ctx->inputs[0]->incfg.formats->formats[i]);
    *depth = desc->comp[0].depth;
    *be = desc->flags & AV_PIX_FMT_FLAG_BE;
    return true;
}

bool ff_vive_extract_formats_input(uint64_t raw, uint64_t be, uint64_t *code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    const enum AVPixelFormat *const lists[] = { in_pixfmts_le, in_pixfmts_be };
    *code = (int64_t)ff_formats_ref(ff_make_pixel_format_list(lists[!!be]), &ctx->inputs[0]->outcfg.formats);
    return true;
}

bool ff_vive_extract_formats_alpha(uint64_t raw, uint64_t *code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    *code = (int64_t)ff_formats_ref(ff_make_formats_list_singleton(AVALPHA_MODE_STRAIGHT),
                                    &ctx->inputs[0]->outcfg.alpha_modes);
    return true;
}

bool ff_vive_extract_formats_output(uint64_t raw, uint64_t i, uint64_t token, uint64_t *code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    const enum AVPixelFormat *const lists[] = {
        out8_pixfmts, out9le_pixfmts, out9be_pixfmts, out10le_pixfmts, out10be_pixfmts,
        out12le_pixfmts, out12be_pixfmts, out14le_pixfmts, out14be_pixfmts,
        out16le_pixfmts, out16be_pixfmts, out32le_pixfmts, out32be_pixfmts,
    };
    *code = (int64_t)ff_formats_ref(ff_make_pixel_format_list(lists[token]), &ctx->outputs[i]->incfg.formats);
    return true;
}

static int query_formats(AVFilterContext *ctx)
{
    AVFilterLink *input = ctx->inputs[0];
    const AVFilterFormats *formats = input->incfg.formats;
    uint64_t result;
    return vive_extract_query((uintptr_t)ctx, formats ? formats->nb_formats : 0,
                              !!input->outcfg.formats, ctx->nb_outputs, (int64_t)AVERROR(EAGAIN),
                              &result) ? (int)result : AVERROR_BUG;
}

bool ff_vive_extract_alpha_init(uint64_t raw, uint64_t mask, uint64_t index)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    ExtractPlanesContext *s = ctx->priv;
    s->requested_planes = mask;
    s->map[0] = index;
    return true;
}

bool ff_vive_extract_name(uint64_t raw, uint64_t *address)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    *address = (uintptr_t)av_asprintf("out%d", ctx->nb_outputs);
    return *address != 0;
}

bool ff_vive_extract_append(uint64_t raw, uint64_t plane, uint64_t name, uint64_t *code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    ExtractPlanesContext *s = ctx->priv;
    AVFilterPad pad = { .name = (void *)(uintptr_t)name, .type = AVMEDIA_TYPE_VIDEO, .config_props = config_output };
    s->map[ctx->nb_outputs] = plane;
    *code = (int64_t)ff_append_outpad_free_name(ctx, &pad);
    return true;
}

static int init(AVFilterContext *ctx)
{
    uint64_t result;
    return vive_extract_init((uintptr_t)ctx, 0, ((ExtractPlanesContext *)ctx->priv)->requested_planes,
                             (int64_t)AVERROR(ENOMEM), &result) ? (int)result : AVERROR_BUG;
}

#if CONFIG_ALPHAEXTRACT_FILTER
static int init_alphaextract(AVFilterContext *ctx)
{
    uint64_t result;
    return vive_extract_init((uintptr_t)ctx, 1, 0, (int64_t)AVERROR(ENOMEM), &result) ? (int)result : AVERROR_BUG;
}
#endif

bool ff_vive_extract_layout(uint64_t raw, uint64_t unit, uint64_t step, uint64_t packed, uint64_t *code)
{
    AVFilterLink *input = (void *)(uintptr_t)raw;
    ExtractPlanesContext *s = input->dst->priv;
    *code = (int64_t)av_image_fill_linesizes(s->linesize, input->format, input->w);
    s->depth = unit;
    s->step = step;
    s->is_packed = packed;
    return true;
}

bool ff_vive_extract_rgba(uint64_t raw, uint64_t *map)
{
    AVFilterLink *input = (void *)(uintptr_t)raw;
    uint8_t order[4];
    ff_fill_rgba_map(order, input->format);
    *map = (uint64_t)order[0] | ((uint64_t)order[1] << 8) | ((uint64_t)order[2] << 16) | ((uint64_t)order[3] << 24);
    return true;
}

bool ff_vive_extract_map(uint64_t raw, uint64_t i, uint64_t *old)
{
    AVFilterLink *input = (void *)(uintptr_t)raw;
    *old = ((ExtractPlanesContext *)input->dst->priv)->map[i];
    return true;
}

bool ff_vive_extract_set_map(uint64_t raw, uint64_t i, uint64_t physical)
{
    AVFilterLink *input = (void *)(uintptr_t)raw;
    ((ExtractPlanesContext *)input->dst->priv)->map[i] = physical;
    return true;
}

bool ff_vive_extract_unavailable(uint64_t raw)
{
    AVFilterLink *input = (void *)(uintptr_t)raw;
    av_log(input->dst, AV_LOG_ERROR, "Requested planes not available.\n");
    return true;
}

static int config_input(AVFilterLink *input)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(input->format);
    ExtractPlanesContext *s = input->dst->priv;
    uint64_t result;
    return vive_extract_input((uintptr_t)input, s->requested_planes, desc->flags & AV_PIX_FMT_FLAG_RGB,
                              desc->flags & AV_PIX_FMT_FLAG_ALPHA, desc->nb_components,
                              desc->flags & AV_PIX_FMT_FLAG_PLANAR, desc->comp[0].depth,
                              av_get_padded_bits_per_pixel(desc), (int64_t)AVERROR(EINVAL), &result)
           ? (int)result : AVERROR_BUG;
}

static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    AVFilterLink *input = ctx->inputs[0];
    ExtractPlanesContext *s = ctx->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(input->format);
    uint64_t w, h;
    if (!vive_extract_dimensions(s->map[FF_OUTLINK_IDX(out)], input->w, input->h,
                                 desc->log2_chroma_w, desc->log2_chroma_h, &w, &h))
        return AVERROR_BUG;
    out->w = w;
    out->h = h;
    return 0;
}

typedef struct ExtractView {
    uint8_t *top;
    uintptr_t low;
    size_t width, rows;
    int stride;
} ExtractView;

typedef struct ExtractJob {
    AVFilterContext *ctx;
    AVFrame *input, *output;
    /* Input slots 0..3 and the four FIFO-held output views in pad order. */
    ExtractView views[8];
} ExtractJob;

static bool extract_view(ExtractView *view, const AVFrame *frame, int p,
                         size_t width, size_t rows, bool writable)
{
    const uintptr_t top = (uintptr_t)frame->data[p];
    const int stride = frame->linesize[p];
    const uint64_t pitch = stride < 0 ? -(int64_t)stride : stride;
    if (!width || !rows)
        return true;
    if (!top || (writable && rows > 1 && pitch < width))
        return false;
    if (frame->buf[0]) {
        AVBufferRef *owner = ff_vive_plane_owner(frame, p, width, rows, stride);
        if (!owner)
            return false;
        if (writable && (owner->buffer->flags & AV_BUFFER_FLAG_READONLY)) {
            /* A later covering view may carry an independent write grant. */
            for (unsigned i = 0; i < AV_NUM_DATA_POINTERS + (unsigned)frame->nb_extended_buf; i++) {
                AVBufferRef *other = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
                if (other && !(other->buffer->flags & AV_BUFFER_FLAG_READONLY) &&
                    ff_vive_fits_plane(other, top, width, rows, stride)) {
                    owner = other;
                    break;
                }
            }
            if (owner->buffer->flags & AV_BUFFER_FLAG_READONLY)
                return false;
        }
    }
    /* Extents are derived from the negotiated int dimensions and int pitch. */
    const uint64_t tail = (rows - 1) * pitch;
    if (stride < 0 ? top < tail : UINTPTR_MAX - top < tail)
        return false;
    const uintptr_t low = stride < 0 ? top - tail : top;
    if (width > UINTPTR_MAX - (low + tail))
        return false;
    *view = (ExtractView){ frame->data[p], low, width, rows, stride };
    return true;
}

bool ff_vive_extract_status(uint64_t raw, uint64_t i, uint64_t *status)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    *status = (int64_t)ff_outlink_get_status(job->ctx->outputs[i]);
    return true;
}

bool ff_vive_extract_backward(uint64_t raw, uint64_t status)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    ff_inlink_set_status(job->ctx->inputs[0], (int)status);
    return true;
}

bool ff_vive_extract_take(uint64_t raw, uint64_t *input, uint64_t *code)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    *code = (int64_t)ff_inlink_consume_frame(job->ctx->inputs[0], &job->input);
    *input = (uintptr_t)job->input;
    return true;
}

bool ff_vive_extract_ack(uint64_t raw, uint64_t *set, uint64_t *code, uint64_t *pts)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    int status = 0;
    int64_t time = 0;
    *set = ff_inlink_acknowledge_status(job->ctx->inputs[0], &status, &time);
    *code = (int64_t)status;
    *pts = time;
    return true;
}

bool ff_vive_extract_forward_status(uint64_t raw, uint64_t i, uint64_t status, uint64_t pts)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    ff_outlink_set_status(job->ctx->outputs[i], (int)status, (int64_t)pts);
    return true;
}

bool ff_vive_extract_wanted(uint64_t raw, uint64_t i, uint64_t *yes)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    *yes = ff_outlink_frame_wanted(job->ctx->outputs[i]);
    return true;
}

bool ff_vive_extract_request(uint64_t raw)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    ff_inlink_request_frame(job->ctx->inputs[0]);
    return true;
}

bool ff_vive_extract_new(uint64_t raw, uint64_t i, uint64_t *output)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    AVFilterLink *out = job->ctx->outputs[i];
    job->output = ff_get_video_buffer(out, out->w, out->h);
    *output = (uintptr_t)job->output;
    return job->output != NULL;
}

bool ff_vive_extract_properties(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = (int64_t)av_frame_copy_props((void *)(uintptr_t)dst, (const void *)(uintptr_t)src);
    return true;
}

bool ff_vive_extract_range(uint64_t dst)
{
    ((AVFrame *)(uintptr_t)dst)->color_range = AVCOL_RANGE_JPEG;
    return true;
}

bool ff_vive_extract_project(uint64_t raw, uint64_t i, uint64_t *plane, uint64_t *height, uint64_t *packed, uint64_t *components)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    const ExtractPlanesContext *s = job->ctx->priv;
    const AVFrame *src = job->input;
    const AVFilterLink *out = job->ctx->outputs[i];
    const ptrdiff_t units[] = { 1, 1, 1, 1 };
    size_t rows[4];
    const int bytes = av_image_get_linesize(out->format, out->w, 0);
    if (bytes < 0 || av_image_fill_plane_sizes(rows, src->format, src->height, units) < 0)
        return false;
    for (int p = 0; p < 4; p++)
        if (!extract_view(&job->views[p], src, p, s->linesize[p], rows[p], false))
            return false;
    if (!extract_view(&job->views[4 + i], job->output, 0, bytes, out->h, true))
        return false;
    *plane = s->map[i];
    *height = out->h;
    *packed = s->is_packed;
    *components = av_pix_fmt_desc_get(src->format)->nb_components;
    return true;
}

bool ff_vive_extract_view(uint64_t raw, uint64_t i, uint64_t *low, uint64_t *width, uint64_t *rows, uint64_t *pitch)
{
    const ExtractView *v = &((ExtractJob *)(uintptr_t)raw)->views[i];
    *low = v->low;
    *width = v->width;
    *rows = v->rows;
    *pitch = v->stride < 0 ? -(int64_t)v->stride : v->stride;
    return true;
}

bool ff_vive_extract_copy_packed(uint64_t raw, uint64_t i, uint64_t plane, uint64_t y)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    const ExtractPlanesContext *s = job->ctx->priv;
    const ExtractView *src = &job->views[0], *dst = &job->views[4 + i];
    if (y >= src->rows || y >= dst->rows)
        return false;
    return vive_extract_packed(src->top + (int64_t)y * src->stride, src->width,
                               dst->top + (int64_t)y * dst->stride, dst->width,
                               job->ctx->outputs[i]->w, s->step, s->depth, plane);
}

bool ff_vive_extract_copy_planar(uint64_t raw, uint64_t i, uint64_t plane, uint64_t y)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    const ExtractView *src = &job->views[plane], *dst = &job->views[4 + i];
    if (y >= src->rows || y >= dst->rows || src->width != dst->width)
        return false;
    return vive_extract_planar(src->top + (int64_t)y * src->stride, src->width,
                               dst->top + (int64_t)y * dst->stride, dst->width);
}

bool ff_vive_extract_free(uint64_t raw)
{
    AVFrame *frame = (void *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_extract_send(uint64_t raw, uint64_t i, uint64_t output, uint64_t *code)
{
    ExtractJob *job = (void *)(uintptr_t)raw;
    *code = (int64_t)ff_filter_frame(job->ctx->outputs[i], (void *)(uintptr_t)output);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    ExtractJob job = { .ctx = ctx };
    uint64_t result;
    return vive_extract_activate((uintptr_t)&job, ctx->nb_outputs, (int64_t)AVERROR(ENOMEM),
                                 (int64_t)AVERROR(EINVAL), (int64_t)FFERROR_NOT_READY, &result)
           ? (int)result : AVERROR_BUG;
}
