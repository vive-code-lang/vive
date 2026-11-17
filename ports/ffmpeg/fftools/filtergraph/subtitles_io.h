/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_sub_rect(uint64_t rect, uint64_t *bitmap, uint64_t *x, uint64_t *y, uint64_t *width, uint64_t *height)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    *bitmap = r->type == SUBTITLE_BITMAP;
    *x = r->x; *y = r->y;
    *width = r->w; *height = r->h;
    return true;
}

bool vfg_sub_rect_warning(uint64_t rect, uint64_t w, uint64_t h, uint64_t kind)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    if (kind)
        av_log(NULL, AV_LOG_WARNING, "sub2video: rectangle (%d %d %d %d) overflowing %d %d\n", r->x, r->y, r->w, r->h, (int)w, (int)h);
    else
        av_log(NULL, AV_LOG_WARNING, "sub2video: non-bitmap subtitle\n");
    return true;
}

bool vfg_sub_paint(uint64_t dst, uint64_t stride, uint64_t rect, uint64_t row)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    const uint8_t *pixels = r->data[0] + (ptrdiff_t)row * r->linesize[0];
    uint8_t *output = (uint8_t *)(uintptr_t)dst + ((ptrdiff_t)r->y + (ptrdiff_t)row) * (int)stride + (ptrdiff_t)r->x * 4;
    return vive_ffmpeg_fg_subtitle_palette(pixels, r->w, r->data[1], 256 * 4, output, (size_t)r->w * 4, r->w);
}

bool vfg_sub_new_canvas(uint64_t input, uint64_t *code)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    AVFrame *f = p->sub2video.frame;
    av_frame_unref(f);
    f->width = p->width; f->height = p->height; f->format = p->format;
    f->colorspace = p->color_space; f->color_range = p->color_range; f->alpha_mode = p->alpha_mode;
    *code = av_frame_get_buffer(f, 0);
    return true;
}

bool vfg_sub_clear_canvas(uint64_t input)
{
    AVFrame *f = ((InputFilterPriv *)(uintptr_t)input)->sub2video.frame;
    memset(f->data[0], 0, f->height * f->linesize[0]);
    return true;
}

bool vfg_sub_add_ref(uint64_t input, uint64_t pts, uint64_t *code)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    AVFrame *f = p->sub2video.frame;
    av_assert1(f->data[0]);
    p->sub2video.last_pts = f->pts = (int64_t)pts;
    *code = av_buffersrc_add_frame_flags(p->ifilter.filter, f, AV_BUFFERSRC_FLAG_KEEP_REF | AV_BUFFERSRC_FLAG_PUSH);
    return true;
}

bool vfg_sub_push_error(uint64_t input, uint64_t code)
{
    av_log(((InputFilterPriv *)(uintptr_t)input)->ifilter.graph, AV_LOG_WARNING,
           "Error while add the frame to buffer source(%s).\n", av_err2str((int)code));
    return true;
}

bool vfg_sub_picture(uint64_t sub, uint64_t *pts, uint64_t *start, uint64_t *end, uint64_t *n)
{
    const AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *pts = s->pts; *start = s->start_display_time; *end = s->end_display_time; *n = s->num_rects;
    return true;
}

bool vfg_sub_rescale(uint64_t input, uint64_t pts, uint64_t tb, uint64_t *ts)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    *ts = av_rescale_q((int64_t)pts, tb ? *(AVRational *)(uintptr_t)tb : AV_TIME_BASE_Q, p->time_base);
    return true;
}

bool vfg_sub_times(uint64_t input, uint64_t *last, uint64_t *end, uint64_t *initial)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    *last = p->sub2video.last_pts; *end = p->sub2video.end_pts; *initial = p->sub2video.initialize;
    return true;
}

bool vfg_sub_blank(uint64_t input, uint64_t *code)
{
    *code = sub2video_get_blank_frame((InputFilterPriv *)(uintptr_t)input);
    return true;
}

bool vfg_sub_blank_error(uint64_t input)
{
    av_log(((InputFilterPriv *)(uintptr_t)input)->ifilter.graph, AV_LOG_ERROR, "Impossible to get a blank canvas.\n");
    return true;
}

bool vfg_sub_paint_rect(uint64_t input, uint64_t sub, uint64_t i)
{
    AVFrame *f = ((InputFilterPriv *)(uintptr_t)input)->sub2video.frame;
    sub2video_copy_rect(f->data[0], f->linesize[0], f->width, f->height, ((AVSubtitle *)(uintptr_t)sub)->rects[i]);
    return true;
}

bool vfg_sub_push(uint64_t input, uint64_t pts)
{
    sub2video_push_ref((InputFilterPriv *)(uintptr_t)input, (int64_t)pts);
    return true;
}

bool vfg_sub_store_end(uint64_t input, uint64_t end)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    p->sub2video.end_pts = (int64_t)end;
    p->sub2video.initialize = 0;
    return true;
}

bool vfg_sub_update(uint64_t input, uint64_t stamp, uint64_t sub)
{
    sub2video_update((InputFilterPriv *)(uintptr_t)input, (int64_t)stamp, (AVSubtitle *)(uintptr_t)sub);
    return true;
}

bool vfg_sub_make_frame(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool vfg_sub_move(uint64_t dst, uint64_t src)
{
    av_frame_move_ref((AVFrame *)(uintptr_t)dst, (AVFrame *)(uintptr_t)src);
    return true;
}

bool vfg_sub_enqueue(uint64_t input, uint64_t frame, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = av_fifo_write(((InputFilterPriv *)(uintptr_t)input)->frame_queue, &f, 1);
    return true;
}

bool vfg_sub_free_frame(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool vfg_sub_frame_data(uint64_t frame, uint64_t *buffered, uint64_t *sub)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *buffered = !!f->buf[0];
    *sub = f->buf[0] ? (uintptr_t)f->buf[0]->data : 0;
    return true;
}

bool vfg_sub_heartbeat(uint64_t input, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    sub2video_heartbeat((InputFilter *)(uintptr_t)input, f->pts, f->time_base);
    return true;
}

bool vfg_sub_close(uint64_t input, uint64_t *code)
{
    *code = av_buffersrc_add_frame(((InputFilter *)(uintptr_t)input)->filter, NULL);
    return true;
}

bool vfg_sub_resize(uint64_t input, uint64_t frame)
{
    InputFilterPriv *p = (InputFilterPriv *)(uintptr_t)input;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    if (f->width) p->width = f->width;
    if (f->height) p->height = f->height;
    return true;
}
