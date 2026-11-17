/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in the original libavfilter/vf_aspect.c after get_aspect_ratio. */
static int vive_aspect_config(AVFilterLink *outlink, int setdar)
{
    AVFilterContext *ctx = outlink->src;
    AVFilterLink *inlink = ctx->inputs[0];
    AspectContext *s = ctx->priv;
    AVRational input = inlink->sample_aspect_ratio, saved = s->sar;
    AVRational *requested = setdar ? &s->dar : &s->sar;
    uint64_t ln, ld, fn, fd, on, od, nn, nd;
    int ret = get_aspect_ratio(inlink, requested);

    if (ret < 0)
        return ret;
    if (!vive_aspect_plan(setdar, inlink->w, inlink->h, input.num, input.den,
                          saved.num, saved.den, requested->num, requested->den,
                          &ln, &ld, &fn, &fd, &on, &od, &nn, &nd)) {
        av_log(ctx, AV_LOG_ERROR, "Invalid string '%s' for aspect ratio\n", s->ratio_expr);
        return AVERROR(EINVAL);
    }
    s->sar = (AVRational){ (int)fn, (int)fd };
    outlink->sample_aspect_ratio = (AVRational){ (int)ln, (int)ld };
    if (setdar)
        av_log(ctx, AV_LOG_VERBOSE, "w:%d h:%d dar:%d/%d sar:%d/%d -> dar:%d/%d sar:%d/%d\n",
               inlink->w, inlink->h, (int)on, (int)od, input.num, input.den,
               (int)nn, (int)nd, (int)ln, (int)ld);
    else
        av_log(ctx, AV_LOG_VERBOSE, "w:%d h:%d sar:%d/%d dar:%d/%d -> sar:%d/%d dar:%d/%d\n",
               inlink->w, inlink->h, input.num, input.den, (int)on, (int)od,
               (int)ln, (int)ld, (int)nn, (int)nd);
    return 0;
}
