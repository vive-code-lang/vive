/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vds_slice(AVFilterContext *ctx, void *arg, int index, int jobs)
{
    DatascopeContext *s = ctx->priv;
    ThreadData *td = arg;
    FFDrawColor color = { 0 }, reverse = { 0 };
    VDSPicture pic = { .ctx = ctx, .draw = &s->draw, .input = td->in, .output = td->out,
        .palette = { &s->black, &s->white, &s->gray, &s->yellow, &color, &reverse } };
    return vive_datascope_slice((uintptr_t)&pic, td->out->width, td->out->height,
                                td->in->width, td->in->height, s->x, s->y, td->xoff, td->yoff,
                                s->components, FFMAX(s->nb_planes, s->nb_comps), s->chars,
                                td->PP, s->mode, s->dformat, index, jobs) ? 0 : AVERROR_BUG;
}

bool vds_run_slices(uint64_t job, uint64_t xoff, uint64_t yoff, uint64_t count, uint64_t jobs)
{
    VDSPicture *pic = vds_picture(job);
    ThreadData td = { .in = pic->input, .out = pic->output, .xoff = xoff, .yoff = yoff, .PP = count };
    return ff_filter_execute(pic->ctx, vds_slice, &td, NULL, jobs) >= 0;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    AVFilterContext *ctx = link->dst;
    DatascopeContext *s = ctx->priv;
    AVFilterLink *dst = ctx->outputs[0];
    AVFrame *out = ff_get_video_buffer(dst, dst->w, dst->h);
    VDSPicture pic = { .ctx = ctx, .draw = &s->draw, .input = in, .output = out,
                       .palette = { &s->black, &s->white, &s->gray, &s->yellow } };
    int result = AVERROR(ENOMEM);
    if (out) {
        av_frame_copy_props(out, in);
        result = vive_datascope_layout((uintptr_t)&pic, dst->w, dst->h, s->x, s->y, s->components,
                                       FFMAX(s->nb_planes, s->nb_comps), s->chars,
                                       s->axis, ff_filter_get_nb_threads(ctx)) ? 0 : AVERROR_BUG;
    }
    av_frame_free(&in);
    if (result < 0) {
        av_frame_free(&out);
        return result;
    }
    return ff_filter_frame(dst, out);
}
