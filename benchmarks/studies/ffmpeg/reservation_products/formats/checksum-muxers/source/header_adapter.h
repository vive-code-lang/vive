/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "hashenc_adapter.h"

enum FramehashHeaderField {
    FH_TIME_BASE, FH_MEDIA, FH_CODEC, FH_SAMPLE_RATE, FH_CHANNELS,
    FH_DIMENSIONS, FH_SAR, FH_SOFTWARE, FH_DONE
};

static int ff_vive_framehash_emit(AVFormatContext *s, AVStream *st, unsigned index, uint64_t tag,
                                  const char *channels)
{
    char line[320];
    const char *text = "";
    const AVCodecParameters *par = st ? st->codecpar : NULL;
    uint64_t written;
    int first = 0, second = 0;
    switch (tag) {
    case FH_TIME_BASE:
        first = st->time_base.num;
        second = st->time_base.den;
        break;
    case FH_MEDIA:
        text = av_get_media_type_string(par->codec_type);
        if (!text)
            text = "(null)";
        break;
    case FH_CODEC:
        text = avcodec_get_name(par->codec_id);
        break;
    case FH_SAMPLE_RATE:
        first = par->sample_rate;
        break;
    case FH_CHANNELS:
        text = channels;
        break;
    case FH_DIMENSIONS:
        first = par->width;
        second = par->height;
        break;
    case FH_SAR:
        first = st->sample_aspect_ratio.num;
        second = st->sample_aspect_ratio.den;
        break;
    case FH_SOFTWARE:
        text = LIBAVFORMAT_IDENT;
        break;
    }
    if (!vive_framehash_header_line((const uint8_t *)text, strlen(text), (uint8_t *)line,
                                    sizeof(line), tag, index, first, second, &written))
        return AVERROR_BUG;
    avio_write(s->pb, (const uint8_t *)line, written);
    return 0;
}

int ff_framehash_write_header(AVFormatContext *s)
{
    const int exact = !!(s->flags & AVFMT_FLAG_BITEXACT);
    uint64_t tag;
    int ret;
    if (!vive_framehash_header_tag(s->nb_streams, exact, 0, UINT64_MAX, &tag))
        return AVERROR_BUG;
    if (tag != FH_DONE && (ret = ff_vive_framehash_emit(s, NULL, 0, tag, NULL)) < 0)
        return ret;
    for (unsigned i = 0; i < s->nb_streams; i++) {
        AVStream *st = s->streams[i];
        char channels[256];
        for (unsigned ordinal = 0; ; ordinal++) {
            if (!vive_framehash_header_tag(s->nb_streams, exact, st->codecpar->codec_type, ordinal, &tag))
                return AVERROR_BUG;
            if (tag == FH_DONE)
                break;
            if (tag == FH_SAMPLE_RATE) {
                ret = av_channel_layout_describe(&st->codecpar->ch_layout, channels, sizeof(channels));
                if (ret < 0)
                    return ret;
            }
            if ((ret = ff_vive_framehash_emit(s, st, i, tag, channels)) < 0)
                return ret;
        }
    }
    return 0;
}
