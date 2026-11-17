/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_game_audio.h>
#include "libavutil/intreadwrite.h"

bool ff_vive_game_audio(uint64_t ref, uint64_t codec, uint64_t channels,
                        uint64_t rate, uint64_t align)
{
    static const enum AVCodecID ids[] = {
        AV_CODEC_ID_ADPCM_PSX, AV_CODEC_ID_PCM_S16LE_PLANAR, AV_CODEC_ID_MP3,
        AV_CODEC_ID_PCM_S16BE, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_ATRAC3,
        AV_CODEC_ID_ADPCM_IMA_DAT4, AV_CODEC_ID_ADPCM_IMA_WAV, AV_CODEC_ID_ADPCM_DTK,
        AV_CODEC_ID_PCM_S16BE_PLANAR, AV_CODEC_ID_PCM_S8_PLANAR, AV_CODEC_ID_PCM_S8,
        AV_CODEC_ID_SDX2_DPCM, AV_CODEC_ID_ADPCM_IMA_WS, AV_CODEC_ID_ADPCM_AICA,
        AV_CODEC_ID_ADPCM_THP, AV_CODEC_ID_PCM_U8, AV_CODEC_ID_ADPCM_IMA_QT,
        AV_CODEC_ID_ADPCM_THP_LE, AV_CODEC_ID_ADPCM_IMA_RAD, AV_CODEC_ID_XMA2,
    };
    AVCodecParameters *par = psx_input(ref)->stream->codecpar;
    par->codec_id = ids[codec];
    par->ch_layout.nb_channels = channels;
    par->sample_rate = rate;
    par->block_align = align;
    return true;
}

bool ff_vive_game_layout(uint64_t ref, uint64_t channels)
{
    psx_input(ref)->stream->codecpar->ch_layout = channels == 1
        ? (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO : (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
    return true;
}

bool ff_vive_game_bits(uint64_t ref, uint64_t width)
{
    psx_input(ref)->stream->codecpar->bits_per_coded_sample = width;
    return true;
}

bool ff_vive_game_unsupported(uint64_t ref, uint64_t reason, uint64_t value)
{
    static const char *const messages[] = {
        "Codec %d", "Unsupported version: %d", "Unsupported type: %X",
        "Unsupported coding: %X", "codec %d", "channels %d>2", "coef_type & 1",
    };
    PsxInput *input = psx_input(ref);
    avpriv_request_sample(input->format, messages[reason], (unsigned)value);
    input->error = AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_game_extra(uint64_t ref, uint64_t size)
{
    PsxInput *input = psx_input(ref);
    int ret = ff_alloc_extradata(input->stream->codecpar, size);
    if (ret >= 0)
        return true;
    input->error = ret;
    return false;
}

bool ff_vive_game_extra16le(uint64_t ref, uint64_t offset, uint64_t value)
{
    AV_WL16(psx_input(ref)->stream->codecpar->extradata + offset, value);
    return true;
}

bool ff_vive_game_extra8(uint64_t ref, uint64_t offset, uint64_t *value)
{
    *value = psx_input(ref)->stream->codecpar->extradata[offset];
    return true;
}

bool ff_vive_game_extra32be(uint64_t ref, uint64_t offset, uint64_t *value)
{
    *value = AV_RB32(psx_input(ref)->stream->codecpar->extradata + offset);
    return true;
}

bool ff_vive_game_extra_read(uint64_t ref, uint64_t offset, uint64_t size)
{
    PsxInput *input = psx_input(ref);
    int ret = ffio_read_size(input->format->pb, input->stream->codecpar->extradata + offset, size);
    if (ret >= 0)
        return true;
    input->error = ret;
    return false;
}

bool ff_vive_game_packet_byte(uint64_t ref, uint64_t offset)
{
    PsxInput *input = psx_input(ref);
    input->packet->data[offset] = avio_r8(input->format->pb);
    return true;
}

bool ff_vive_game_read8(uint64_t ref, uint64_t *value)
{
    *value = avio_r8(psx_input(ref)->format->pb);
    return true;
}

bool ff_vive_game_set_tag(uint64_t ref, uint64_t tag)
{
    psx_input(ref)->stream->codecpar->codec_tag = tag;
    return true;
}

bool ff_vive_game_get_tag(uint64_t ref, uint64_t *tag)
{
    *tag = psx_input(ref)->stream->codecpar->codec_tag;
    return true;
}

bool ff_vive_game_take_extra(uint64_t ref, uint64_t size)
{
    PsxInput *input = psx_input(ref);
    int ret = ff_get_extradata(input->format, input->stream->codecpar, input->format->pb, size);
    if (ret >= 0)
        return true;
    input->error = ret;
    return false;
}

bool ff_vive_game_packet_duration(uint64_t ref, uint64_t samples)
{
    psx_input(ref)->packet->duration = samples;
    return true;
}

bool ff_vive_game_packet_first(uint64_t ref, uint64_t *size, uint64_t *first)
{
    AVPacket *packet = psx_input(ref)->packet;
    *size = packet->size;
    *first = packet->size ? packet->data[0] : 0;
    return true;
}

bool ff_vive_rsd_report(uint64_t ref, uint64_t reason, uint64_t value)
{
    PsxInput *input = psx_input(ref);
    if (reason == 0) {
        avpriv_request_sample(input->format, "Codec tag: %s", av_fourcc2str(value));
        input->error = AVERROR_PATCHWELCOME;
    } else if (reason == 1) {
        av_log(input->format, AV_LOG_ERROR, "Unknown codec tag: %s\n", av_fourcc2str(value));
    } else {
        av_log(input->format, AV_LOG_ERROR, "Invalid number of channels: %d\n", (int)value);
    }
    return true;
}
