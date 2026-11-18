/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vds_write_pixel(uint64_t job, uint64_t plane, uint64_t y, uint64_t offset,
                     uint64_t wide, uint64_t value)
{
    AVFrame *out = vds_picture(job)->output;
    AVBufferRef *storage = av_frame_get_plane_buffer(out, plane);
    uint8_t *row = out->data[plane] + (ptrdiff_t)y * out->linesize[plane];
    return vive_oscilloscope_store(storage->data, storage->size, (size_t)(row - storage->data) + offset,
                                   wide, value, HAVE_BIGENDIAN);
}

bool vds_ink(uint64_t job, uint64_t selected, uint64_t plane, uint64_t lane,
             uint64_t wide, uint64_t *value)
{
    FFDrawColor *color = vds_picture(job)->palette[selected];
    *value = wide ? color->comp[plane].u16[lane] : color->comp[plane].u8[lane];
    return true;
}

bool vds_osc_report(uint64_t job, uint64_t letter, uint64_t x, uint64_t y,
                    uint64_t mean, uint64_t minimum, uint64_t maximum)
{
    char text[128];
    int n = snprintf(text, sizeof(text), "%c avg:%.1f min:%d max:%d",
                     (int)letter, (double)av_int2float(mean), (int)minimum, (int)maximum);
    return vive_datascope_text((const uint8_t *)text, n, job, 1, x, y, 0);
}

static int update_oscilloscope(AVFilterContext *ctx)
{
    OscilloscopeContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    ff_draw_color(&s->draw, &s->dark, (uint8_t[]){ 0, 0, 0, s->o * 255 });
    return vive_oscilloscope_geometry(s->geometry, sizeof(s->geometry), in->w, in->h,
                                      av_float2int(s->xpos), av_float2int(s->ypos),
                                      av_float2int(s->tx), av_float2int(s->ty),
                                      av_float2int(s->twidth), av_float2int(s->theight),
                                      av_float2int(s->size), av_float2int(s->tilt)) ? 0 : AVERROR_BUG;
}

static int oscilloscope_filter_frame(AVFilterLink *link, AVFrame *frame)
{
    OscilloscopeContext *s = link->dst->priv;
    FFDrawColor color = { 0 };
    VDSPicture pic = { .draw = &s->draw, .input = frame, .output = frame,
        .palette = { &s->dark, &s->white, &s->gray, [4] = &color,
                     [6] = s->colors[0], s->colors[1], s->colors[2], s->colors[3] } };
    uint8_t shape[16] = { s->draw.nb_planes, s->nb_comps, s->draw.pixelstep[0] };
    memcpy(shape + 4, s->draw.hsub, 4);
    memcpy(shape + 8, s->draw.vsub, 4);
    for (int p = 0; p < s->draw.nb_planes; ++p)
        shape[12 + p] = s->draw.desc->comp[p].depth;

    if (!vive_oscilloscope_frame((uint8_t *)s->values, s->capacity * sizeof(*s->values),
                                 s->geometry, sizeof(s->geometry), shape, sizeof(shape), (uintptr_t)&pic,
                                 frame->width, frame->height, ff_filter_link(link)->frame_count_in & 1,
                                 s->scope, s->grid, s->statistics, s->components, AV_RL32(s->rgba_map), s->is_rgb)) {
        av_frame_free(&frame);
        return AVERROR_BUG;
    }
    return ff_filter_frame(link->dst->outputs[0], frame);
}
