/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "streams_abi.h"

static AVStream *os_stream(uint64_t raw) { return (AVStream *)(uintptr_t)raw; }

bool ff_vive_os_state(uint64_t ctx, uint64_t index, uint64_t *stream, uint64_t *kind,
                      uint64_t *audio, uint64_t *rate, uint64_t *extra, uint64_t *allocated)
{
    AVStream *st = op_format(ctx)->streams[index];
    *stream = (uintptr_t)st;
    *kind = op_codec_kind(st->codecpar->codec_id);
    *audio = st->codecpar->codec_type == AVMEDIA_TYPE_AUDIO;
    *rate = (int64_t)st->codecpar->sample_rate;
    *extra = st->codecpar->extradata ? st->codecpar->extradata_size : 0;
    *allocated = st->priv_data != NULL;
    return true;
}
bool ff_vive_os_rate(uint64_t stream, uint64_t num, uint64_t den)
{
    avpriv_set_pts_info(os_stream(stream), 64, num, den);
    return true;
}
bool ff_vive_os_own(uint64_t stream, uint64_t *allocated)
{
    AVStream *st = os_stream(stream);
    st->priv_data = av_mallocz(sizeof(OGGStreamContext));
    *allocated = st->priv_data != NULL;
    return true;
}
bool ff_vive_os_clear(uint64_t stream)
{
    memset(os_stream(stream)->priv_data, 0, sizeof(OGGStreamContext));
    return true;
}
bool ff_vive_os_release(uint64_t stream, uint64_t index)
{
    OGGStreamContext *os = os_stream(stream)->priv_data;
    av_freep(&os->header[index]);
    return true;
}
bool ff_vive_os_random(uint64_t *serial) { *serial = av_get_random_seed(); return true; }
bool ff_vive_os_serial(uint64_t ctx, uint64_t index, uint64_t *serial)
{
    OGGStreamContext *os = op_format(ctx)->streams[index]->priv_data;
    *serial = os->serial_num;
    return true;
}
bool ff_vive_os_prepare(uint64_t ctx, uint64_t stream, uint64_t index, uint64_t serial)
{
    AVStream *st = os_stream(stream);
    OGGStreamContext *os = st->priv_data;
    os->page.stream_index = index;
    os->serial_num = serial;
    av_dict_copy(&st->metadata, op_format(ctx)->metadata, AV_DICT_DONT_OVERWRITE);
    return true;
}
bool ff_vive_os_build(uint64_t ctx, uint64_t stream, uint64_t kind, uint64_t chapters, uint64_t *status)
{
    AVFormatContext *s = op_format(ctx);
    AVStream *st = os_stream(stream);
    *status = (int64_t)oh_build((ViveOggHeader){ .out = st->priv_data, .par = st->codecpar,
        .metadata = &st->metadata, .chapters = chapters ? s->chapters : NULL,
        .nb_chapters = chapters ? s->nb_chapters : 0, .bitexact = s->flags & AVFMT_FLAG_BITEXACT,
        .format = s, .stream = st }, kind);
    return true;
}
bool ff_vive_os_split(uint64_t stream, uint64_t first, uint64_t *status)
{
    AVStream *st = os_stream(stream);
    OGGStreamContext *os = st->priv_data;
    *status = (int64_t)avpriv_split_xiph_headers(st->codecpar->extradata, st->codecpar->extradata_size,
                first, (const uint8_t **)os->header, os->header_len);
    if (*status)
        os->header[1] = NULL;
    return true;
}
bool ff_vive_os_xiph_comment(uint64_t ctx, uint64_t stream, uint64_t kind, uint64_t framing, uint64_t *status)
{
    AVFormatContext *s = op_format(ctx);
    AVStream *st = os_stream(stream);
    OGGStreamContext *os = st->priv_data;
    os->header[1] = ogg_write_vorbiscomment(7, s->flags & AVFMT_FLAG_BITEXACT, &os->header_len[1],
                                           &st->metadata, framing, NULL, 0);
    if (!os->header[1]) {
        *status = (int64_t)AVERROR(ENOMEM);
        return true;
    }
    *status = 0;
    return vive_ogg_mux_stream_xiph_prefix(kind, os->header[1], os->header_len[1]);
}
bool ff_vive_os_theora(uint64_t ctx, uint64_t stream, uint64_t *status)
{
    AVStream *st = os_stream(stream);
    OGGStreamContext *os = st->priv_data;
    AVCodecParameters *par = st->codecpar;
    const uint8_t *head = os->header[0];
    size_t available = (size_t)par->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE - (head - par->extradata);
    uint64_t num, den, shift, rev, changed;
    if (!vive_ogg_mux_stream_theora_info(head, available, st->time_base.num, st->time_base.den,
                                         &num, &den, &shift, &rev, &changed))
        return false;
    if (changed) {
        av_log(op_format(ctx), AV_LOG_DEBUG, "Changing time base from %d/%d to %d/%d\n",
               st->time_base.num, st->time_base.den, (int)num, (int)den);
        avpriv_set_pts_info(st, 64, num, den);
    }
    os->kfgshift = shift;
    os->vrev = rev;
    av_log(op_format(ctx), AV_LOG_DEBUG, "theora kfgshift %d, vrev %d\n", os->kfgshift, os->vrev);
    *status = 0;
    return true;
}
bool ff_vive_os_log(uint64_t ctx, uint64_t index, uint64_t reason)
{
    static const char *const names[] = { "FLAC", "Speex", "Opus", "VP8" };
    AVFormatContext *s = op_format(ctx);
    if (reason < 4)
        av_log(s, AV_LOG_ERROR, "Error writing %s headers\n", names[reason]);
    else if (reason == 6)
        av_log(s, AV_LOG_ERROR, "Unsupported codec id in stream %d\n", (int)index);
    else
        av_log(s, AV_LOG_ERROR, "%s", reason == 7 ? "No extradata present\n" : "Extradata corrupted\n");
    return true;
}

static int ogg_init(AVFormatContext *s)
{
    OGGContext *ogg = s->priv_data;
    uint64_t status;
    return vive_ogg_mux_stream_init((uintptr_t)s, s->nb_streams, s->flags & AVFMT_FLAG_BITEXACT,
                                    (int64_t)ogg->serial_offset, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_EXTERNAL;
}
static void ogg_free(AVFormatContext *s) { vive_ogg_mux_stream_close((uintptr_t)s, s->nb_streams); }
