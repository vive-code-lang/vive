/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked decoder. */

bool vdec_subtitles_rect_count(uint64_t sub, uint64_t *n)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *n = s->num_rects;
    return true;
}

bool vdec_subtitles_rects_alloc(uint64_t sub, uint64_t n, uint64_t *ok)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *ok = !!(s->rects = av_calloc(n, sizeof(*s->rects)));
    return true;
}

bool vdec_subtitles_rect_at(uint64_t sub, uint64_t i, uint64_t *rect)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *rect = (uintptr_t)s->rects[i];
    return true;
}

bool vdec_subtitles_rect_new(uint64_t sub, uint64_t i, uint64_t *rect)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *rect = (uintptr_t)(s->rects[i] = av_mallocz(sizeof(*s->rects[0])));
    return true;
}

bool vdec_subtitles_rect_info(uint64_t sub, uint64_t rect, uint64_t src)
{
    AVSubtitleRect *d = (AVSubtitleRect *)(uintptr_t)rect;
    AVSubtitleRect *s = (AVSubtitleRect *)(uintptr_t)src;
    ((AVSubtitle *)(uintptr_t)sub)->num_rects++;
    d->type = s->type;
    d->flags = s->flags;
    d->x = s->x;
    d->y = s->y;
    d->w = s->w;
    d->h = s->h;
    d->nb_colors = s->nb_colors;
    return true;
}

bool vdec_subtitles_text_at(uint64_t rect, uint64_t kind, uint64_t *str)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    *str = (uintptr_t)(kind ? r->ass : r->text);
    return true;
}

bool vdec_subtitles_copy_text(uint64_t rect, uint64_t kind, uint64_t str, uint64_t *ok)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    char *v = av_strdup((const char *)(uintptr_t)str);
    if (kind) r->ass = v;
    else r->text = v;
    *ok = !!v;
    return true;
}

bool vdec_subtitles_plane(uint64_t rect, uint64_t i, uint64_t *bitmap, uint64_t *height, uint64_t *pitch, uint64_t *data)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    *bitmap = r->type == SUBTITLE_BITMAP;
    *height = r->h;
    *pitch = r->linesize[i];
    *data = (uintptr_t)r->data[i];
    return true;
}

bool vdec_subtitles_plane_copy(uint64_t rect, uint64_t i, uint64_t data, uint64_t size, uint64_t pitch, uint64_t *ok)
{
    AVSubtitleRect *r = (AVSubtitleRect *)(uintptr_t)rect;
    r->data[i] = av_memdup((void *)(uintptr_t)data,size);
    if (r->data[i]) r->linesize[i] = (int)pitch;
    *ok = !!r->data[i];
    return true;
}

bool vdec_subtitles_assign(uint64_t dst, uint64_t sub)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *(AVSubtitle *)(uintptr_t)dst = *s;
    return true;
}

bool vdec_subtitles_clear_sub(uint64_t sub)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    avsubtitle_free(s);
    return true;
}

bool vdec_subtitles_free_heap(uint64_t handle)
{
    av_free((void *)(uintptr_t)handle);
    return true;
}

bool vdec_subtitles_new_sub(uint64_t *sub)
{
    *sub = (uintptr_t)av_mallocz(sizeof(AVSubtitle));
    return true;
}

bool vdec_subtitles_copy_sub(uint64_t dst, uint64_t sub, uint64_t *code)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *code = copy_av_subtitle((AVSubtitle *)(uintptr_t)dst,s);
    return true;
}

bool vdec_subtitles_take_sub(uint64_t sub, uint64_t *dst)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *dst = (uintptr_t)av_memdup(s,sizeof(*s));
    if (*dst) memset(s,0,sizeof(*s));
    return true;
}

bool vdec_subtitles_make_buffer(uint64_t sub, uint64_t *buffer)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *buffer = (uintptr_t)av_buffer_create((uint8_t *)s,sizeof(*s),subtitle_free,NULL,0);
    return true;
}

bool vdec_subtitles_set_buffer(uint64_t frame, uint64_t buffer)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->buf[0] = (AVBufferRef *)(uintptr_t)buffer;
    return true;
}

bool vdec_subtitles_wrapped(uint64_t frame, uint64_t *sub)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *sub = f->buf[0] ? (uintptr_t)f->buf[0]->data : 0;
    return true;
}

bool vdec_subtitles_fix(uint64_t dp, uint64_t *enabled)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *enabled = !!(p->flags & DECODER_FLAG_FIX_SUB_DURATION);
    return true;
}

bool vdec_subtitles_slot(uint64_t dp, uint64_t i, uint64_t *frame)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *frame = (uintptr_t)p->sub_prev[i];
    return true;
}

bool vdec_subtitles_pts(uint64_t sub, uint64_t *pts)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *pts = s->pts;
    return true;
}

bool vdec_subtitles_milliseconds(uint64_t delta, uint64_t *end)
{
    *end = (int)av_rescale((int64_t)delta, 1000, AV_TIME_BASE);
    return true;
}

bool vdec_subtitles_display_end(uint64_t sub, uint64_t *end)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *end = s->end_display_time;
    return true;
}

bool vdec_subtitles_reduce_end(uint64_t dp, uint64_t sub, uint64_t end)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    av_log(p,AV_LOG_DEBUG,"Subtitle duration reduced from %"PRId32" to %d%s\n",
           s->end_display_time,(int)end,(int)end <= 0 ? ", dropping it" : "");
    s->end_display_time = (uint32_t)end;
    return true;
}

bool vdec_subtitles_unref(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_unref(f);
    return true;
}

bool vdec_subtitles_move_ref(uint64_t dst, uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_move_ref((AVFrame *)(uintptr_t)dst,f);
    return true;
}

bool vdec_subtitles_swap(uint64_t dp)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    FFSWAP(AVFrame *, p->sub_prev[0],p->sub_prev[1]);
    return true;
}

bool vdec_subtitles_send(uint64_t dp, uint64_t frame, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = sch_dec_send(p->sch,p->sch_idx,0,f);
    return true;
}

bool vdec_subtitles_heartbeat_frame(uint64_t dp, uint64_t *frame)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    *frame = (uintptr_t)p->sub_heartbeat;
    return true;
}

bool vdec_subtitles_wrap(uint64_t frame, uint64_t sub, uint64_t copy, uint64_t *code)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *code = subtitle_wrap_frame(f,s,copy);
    return true;
}

bool vdec_subtitles_set_pts(uint64_t sub, uint64_t pts)
{
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    s->pts = (int64_t)pts;
    return true;
}

bool vdec_subtitles_process(uint64_t dp, uint64_t frame, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *code = process_subtitle(p,f);
    return true;
}

bool vdec_subtitles_opaque(uint64_t pkt, uint64_t *value)
{
    *value = (uintptr_t)((AVPacket *)(uintptr_t)pkt)->opaque;
    return true;
}

bool vdec_subtitles_heartbeat_stamp(uint64_t frame, uint64_t pkt)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    AVPacket *packet = (AVPacket *)(uintptr_t)pkt;
    f->pts = packet->pts;
    f->time_base = packet->time_base;
    f->opaque = (void *)(intptr_t)FRAME_OPAQUE_SUB_HEARTBEAT;
    return true;
}

bool vdec_subtitles_fix_heartbeat(uint64_t dp, uint64_t pkt, uint64_t *code)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVPacket *packet = (AVPacket *)(uintptr_t)pkt;
    *code = fix_sub_duration_heartbeat(p,av_rescale_q(packet->pts,packet->time_base,AV_TIME_BASE_Q));
    return true;
}

bool vdec_subtitles_new_packet(uint64_t *pkt)
{
    *pkt = (uintptr_t)av_packet_alloc();
    return true;
}

bool vdec_subtitles_free_packet(uint64_t pkt)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    av_packet_free(&p);
    return true;
}

bool vdec_subtitles_decode(uint64_t dp, uint64_t sub, uint64_t pkt, uint64_t *code, uint64_t *got)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    int present = 0;
    *code = avcodec_decode_subtitle2(p->dec_ctx,s,&present,(AVPacket *)(uintptr_t)pkt);
    *got = present;
    return true;
}

bool vdec_subtitles_record_error(uint64_t dp, uint64_t code, uint64_t *strict)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    av_log(p,AV_LOG_ERROR,"Error decoding subtitles: %s\n",av_err2str((int)code));
    p->dec.decode_errors++;
    *strict = exit_on_error;
    return true;
}

bool vdec_subtitles_count_decoded(uint64_t dp)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    p->dec.frames_decoded++;
    return true;
}

bool vdec_subtitles_dimensions(uint64_t dp, uint64_t frame)
{
    DecoderPriv *p = (DecoderPriv *)(uintptr_t)dp;
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->width = p->dec_ctx->width;
    f->height = p->dec_ctx->height;
    return true;
}
