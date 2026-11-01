/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_ircam.h>

typedef struct {
    AVFormatContext *format;
    int error;
} IrcamInput;

bool ff_vive_ircam_round_rate(uint64_t bits, uint64_t *rate)
{
    *rate = lrintf(av_int2float(bits));
    return true;
}

bool ff_vive_ircam_codec(uint64_t ref, uint64_t little, uint64_t tag,
                         uint64_t *id, uint64_t *width)
{
    IrcamInput *input = (IrcamInput *)(uintptr_t)ref;
    const AVCodecTag *tags = little ? ff_codec_ircam_le_tags : ff_codec_ircam_be_tags;
    enum AVCodecID codec = ff_codec_get_id(tags, tag);
    if (codec == AV_CODEC_ID_NONE) {
        av_log(input->format, AV_LOG_ERROR, "unknown tag %"PRIx32"\n", (uint32_t)tag);
        return false;
    }
    *id = codec;
    *width = av_get_bits_per_sample(codec);
    return true;
}

bool ff_vive_ircam_excessive_channels(uint64_t ref)
{
    IrcamInput *input = (IrcamInput *)(uintptr_t)ref;
    input->error = AVERROR(ENOSYS);
    return true;
}

bool ff_vive_ircam_publish(uint64_t ref, uint64_t id, uint64_t channels, uint64_t rate,
                           uint64_t bits, uint64_t alignment, uint64_t pad)
{
    IrcamInput *input = (IrcamInput *)(uintptr_t)ref;
    AVStream *st = avformat_new_stream(input->format, NULL);
    if (!st) {
        input->error = AVERROR(ENOMEM);
        return false;
    }
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = id;
    st->codecpar->ch_layout.nb_channels = channels;
    st->codecpar->sample_rate = rate;
    st->codecpar->bits_per_coded_sample = bits;
    st->codecpar->block_align = alignment;
    avpriv_set_pts_info(st, 64, 1, rate);
    avio_skip(input->format->pb, pad);
    return true;
}

static int ircam_probe(const AVProbeData *probe)
{
    return vive_ircam_probe(probe->buf, probe->buf_size) ? AVPROBE_SCORE_MAX / 4 * 3 : 0;
}

static int ircam_read_header(AVFormatContext *format)
{
    IrcamInput input = { format, AVERROR_INVALIDDATA };
    uint8_t fields[12] = { 0 };
    uint64_t little;
    if (!vive_ircam_order(avio_rl32(format->pb), &little))
        return AVERROR_INVALIDDATA;
    /* Native scalar AVIO reads supply zero at EOF, including a short final tag. */
    avio_read(format->pb, fields, sizeof(fields));
    return vive_ircam_open((uintptr_t)&input, fields, sizeof(fields), little, FF_SANE_NB_CHANNELS)
           ? 0 : input.error;
}
