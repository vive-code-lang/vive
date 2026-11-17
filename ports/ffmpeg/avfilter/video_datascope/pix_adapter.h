/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vds_blend(uint64_t job, uint64_t ink, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VDSPicture *pic = vds_picture(job);
    AVFrame *out = pic->output;
    ff_blend_rectangle(pic->draw, pic->palette[ink], out->data, out->linesize, out->width, out->height,
                       x, y, w, h);
    return true;
}

bool vds_heading(uint64_t job, const uint8_t *text, size_t length, uint64_t x, uint64_t y)
{
    return vive_datascope_text(text, length, job, 1, x, y, 0);
}

bool vds_measure_line(uint64_t job, uint64_t c, uint64_t letter, uint64_t x, uint64_t y,
                      uint64_t avg, uint64_t low, uint64_t high, uint64_t rms)
{
    char text[128];
    int n = snprintf(text, sizeof(text), "%c  %07.1f %05d %05d %07.1f", (int)letter,
                     (double)av_int2float(avg), (int)low, (int)high, av_int2double(rms));
    return vive_datascope_text((const uint8_t *)text, n, job, c + 6, x, y, 0);
}

bool vds_deviation_line(uint64_t job, uint64_t c, uint64_t letter, uint64_t x, uint64_t y, uint64_t deviation)
{
    char text[128];
    int n = snprintf(text, sizeof(text), "%c  %07.2f", (int)letter, av_int2double(deviation));
    return vive_datascope_text((const uint8_t *)text, n, job, c + 6, x, y, 0);
}

static int pixscope_filter_frame(AVFilterLink *link, AVFrame *in)
{
    PixscopeContext *s = link->dst->priv;
    AVFilterLink *dst = link->dst->outputs[0];
    AVFrame *out = ff_get_video_buffer(dst, in->width, in->height);
    uint8_t stats[128] = { 0 };
    FFDrawColor color = { 0 };
    VDSPicture pic = { .draw = &s->draw, .input = in, .output = out,
        .palette = { &s->dark, &s->white, &s->black, [4] = &color,
                     [6] = s->colors[0], s->colors[1], s->colors[2], s->colors[3] } };
    int result = AVERROR(ENOMEM);
    if (out) {
        av_frame_copy_props(out, in);
        av_frame_copy(out, in);
        result = vive_pixscope_frame((uint8_t *)s->values, sizeof(s->values), stats, sizeof(stats),
                                     (uintptr_t)&pic, in->width, in->height, s->x, s->y, s->w, s->h,
                                     av_float2int(s->wx), av_float2int(s->wy), s->nb_comps,
                                     AV_RL32(s->rgba_map), s->is_rgb) ? 0 : AVERROR_BUG;
    }
    av_frame_free(&in);
    if (result < 0) {
        av_frame_free(&out);
        return result;
    }
    return ff_filter_frame(dst, out);
}
