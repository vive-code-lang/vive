/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_ircam.h>

static int ircam_write_header(AVFormatContext *format)
{
    AVCodecParameters *par = format->streams[0]->codecpar;
    uint8_t block[1024];
    unsigned tag = ff_codec_get_tag(ff_codec_ircam_le_tags, par->codec_id);
    unsigned rate = av_q2intfloat((AVRational){ par->sample_rate, 1 });
    if (!vive_ircam_put_header(block, sizeof(block), rate, par->ch_layout.nb_channels, tag)) {
        av_log(format, AV_LOG_ERROR, "unsupported codec\n");
        return AVERROR(EINVAL);
    }
    avio_write(format->pb, block, sizeof(block));
    return 0;
}
