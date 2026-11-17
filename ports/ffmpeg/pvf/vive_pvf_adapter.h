/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_pvf.h"

bool ff_vive_pvf_skip(uint64_t h, uint64_t bytes)
{
    AVFormatContext *s = (void *)(uintptr_t)h;
    avio_skip(s->pb, bytes);
    return true;
}

bool ff_vive_pvf_line(uint64_t h, uint8_t *dst, size_t capacity, uint64_t *size)
{
    AVFormatContext *s = (void *)(uintptr_t)h;
    *size = ff_get_line(s->pb, (char *)dst, capacity);
    return true;
}

bool ff_vive_pvf_stream(uint64_t h, uint64_t channels, uint64_t rate, uint64_t bits, uint64_t align,
                        uint64_t *status)
{
    AVFormatContext *s = (void *)(uintptr_t)h;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->sample_rate = rate;
    st->codecpar->codec_id = ff_get_pcm_codec_id(bits, 0, 1, 0xffff);
    st->codecpar->bits_per_coded_sample = bits;
    st->codecpar->block_align = align;
    avpriv_set_pts_info(st, 64, 1, rate);
    *status = 0;
    return true;
}

static int ff_vive_pvf_header(AVFormatContext *s)
{
    uint8_t line[32];
    uint64_t status;
    return vive_pvf_header((uintptr_t)s, line, sizeof(line), FF_SANE_NB_CHANNELS,
                           AVERROR_INVALIDDATA, &status) ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
