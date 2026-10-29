/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct RealTextInput {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    FFTextReader reader;
    AVBPrint text;
    int64_t pos;
    char cached;
} RealTextInput;

bool ff_vive_rt_stream(uint64_t job, uint64_t *made)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    rt->stream = avformat_new_stream(rt->format, NULL);
    *made = rt->stream != NULL;
    return true;
}

bool ff_vive_rt_scan_state(uint64_t effect)
{
    subtitle_scan_status(effect);
    return true;
}

bool ff_vive_rt_reader(uint64_t job)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    ff_text_init_avio(rt->format, &rt->reader, rt->format->pb);
    return true;
}

bool ff_vive_rt_begin(uint64_t job, uint64_t ticks)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    avpriv_set_pts_info(rt->stream, 64, 1, ticks);
    rt->stream->codecpar->codec_type = AVMEDIA_TYPE_SUBTITLE;
    rt->stream->codecpar->codec_id = AV_CODEC_ID_REALTEXT;
    av_bprint_init(&rt->text, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}

bool ff_vive_rt_chunk(uint64_t job, uint64_t *length, uint64_t *kind)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    int n = 0;
    if (!ff_text_eof(&rt->reader)) {
        rt->pos = ff_text_pos(&rt->reader) - (rt->cached != 0);
        n = ff_smil_extract_next_text_chunk(&rt->reader, &rt->text, &rt->cached);
    }
    *length = (int64_t)n;
    *kind = 0;
    return n <= 0 || vive_realtext_chunk((const uint8_t *)rt->text.str, strlen(rt->text.str), kind);
}

bool ff_vive_rt_has_header(uint64_t job, uint64_t *found)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    *found = rt->stream->codecpar->extradata != NULL;
    return true;
}

bool ff_vive_rt_clock(uint64_t job, uint64_t field, uint64_t *found, uint64_t *value)
{
    static const char *const attrs[] = {"duration", "end", "begin"};
    RealTextInput *rt = (void *)(uintptr_t)job;
    const char *p = ff_smil_get_attr_ptr(rt->text.str, attrs[field]);
    *found = p != NULL;
    *value = p ? realtext_read_clock(p, strlen(p)) : 0;
    return true;
}

bool ff_vive_rt_save_header(uint64_t job)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    AVCodecParameters *par = rt->stream->codecpar;
    par->extradata = (uint8_t *)av_strdup(rt->text.str);
    if (!par->extradata)
        return false;
    par->extradata_size = rt->text.len + 1;
    return true;
}

bool ff_vive_rt_insert(uint64_t job, uint64_t merge)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    RealTextContext *ctx = rt->format->priv_data;
    rt->packet = ff_subtitles_queue_insert_bprint(&ctx->q, &rt->text, merge);
    return rt->packet != NULL;
}

bool ff_vive_rt_stamp(uint64_t job, uint64_t pts, uint64_t duration)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    rt->packet->pos = rt->pos;
    rt->packet->pts = (int64_t)pts;
    rt->packet->duration = (int64_t)duration;
    return true;
}

bool ff_vive_rt_clear(uint64_t job)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    av_bprint_clear(&rt->text);
    return true;
}

bool ff_vive_rt_finalize(uint64_t job)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    RealTextContext *ctx = rt->format->priv_data;
    ff_subtitles_queue_finalize(rt->format, &ctx->q);
    return true;
}

bool ff_vive_rt_free(uint64_t job)
{
    RealTextInput *rt = (void *)(uintptr_t)job;
    av_bprint_finalize(&rt->text, NULL);
    return true;
}

static int realtext_read_header(AVFormatContext *s)
{
    static const uint8_t def[] = "60";
    RealTextInput rt;
    uint64_t code;
    rt.format = s;
    rt.cached = 0;
    return vive_realtext_header((uintptr_t)&rt, def, sizeof(def)-1, ULONG_MAX,
                               (int64_t)AVERROR_INVALIDDATA, (int64_t)AVERROR(ENOMEM), &code)
           ? (int)code : AVERROR_INVALIDDATA;
}
