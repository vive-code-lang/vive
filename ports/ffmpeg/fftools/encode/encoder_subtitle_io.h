/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool venc_sub_times(uint64_t sub, uint64_t *pts, uint64_t *start, uint64_t *end, uint64_t *rects)
{
    const AVSubtitle *s = (AVSubtitle *)(uintptr_t)sub;
    *pts = s->pts;
    *start = s->start_display_time;
    *end = s->end_display_time;
    *rects = s->num_rects;
    return true;
}

bool venc_sub_start(uint64_t of, uint64_t *start)
{
    *start = ((OutputFile *)(uintptr_t)of)->start_time;
    return true;
}

bool venc_sub_missing_pts(uint64_t ost, uint64_t *fatal)
{
    av_log(((OutputStream *)(uintptr_t)ost)->enc, AV_LOG_ERROR, "Subtitle packets must have a pts\n");
    *fatal = exit_on_error;
    return true;
}

bool venc_sub_codec(uint64_t ost, uint64_t *dvb, uint64_t *ass)
{
    enum AVCodecID codec = ((OutputStream *)(uintptr_t)ost)->enc->enc_ctx->codec_id;
    *dvb = codec == AV_CODEC_ID_DVB_SUBTITLE;
    *ass = codec == AV_CODEC_ID_ASS;
    return true;
}

bool venc_sub_recording(uint64_t ost, uint64_t pts, uint64_t *ok)
{
    *ok = check_recording_time((OutputStream *)(uintptr_t)ost, (int64_t)pts, AV_TIME_BASE_Q);
    return true;
}

bool venc_sub_packet(uint64_t pkt, uint64_t *code)
{
    *code = av_new_packet((AVPacket *)(uintptr_t)pkt, 1024 * 1024);
    return true;
}

bool venc_sub_encode(uint64_t ost, uint64_t sub, uint64_t pkt, uint64_t pts, uint64_t duration, uint64_t clear, uint64_t split, uint64_t index, uint64_t *size)
{
    Encoder *e = ((OutputStream *)(uintptr_t)ost)->enc;
    AVSubtitle local = *(AVSubtitle *)(uintptr_t)sub;
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    local.pts = (int64_t)pts;
    local.end_display_time = duration;
    local.start_display_time = 0;
    if (clear) {
        local.num_rects = 0;
    } else if (split) {
        local.num_rects = 1;
        local.rects += index;
    }
    e->frames_encoded++;
    *size = avcodec_encode_subtitle(e->enc_ctx, p->data, p->size, &local);
    return true;
}

bool venc_sub_error(uint64_t ost)
{
    av_log(((OutputStream *)(uintptr_t)ost)->enc, AV_LOG_FATAL, "Subtitle encoding failed\n");
    return true;
}

bool venc_sub_finish(uint64_t pkt, uint64_t size, uint64_t pts, uint64_t duration)
{
    AVPacket *p = (AVPacket *)(uintptr_t)pkt;
    av_shrink_packet(p, (int)size);
    p->time_base = AV_TIME_BASE_Q;
    p->pts = p->dts = (int64_t)pts;
    p->duration = (int64_t)duration;
    return true;
}
