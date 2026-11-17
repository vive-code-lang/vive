/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <psx_callbacks.h>
#include "libavcodec/internal.h"
#include "libavformat/avio_internal.h"
#include "libavformat/demux.h"
#include "libavformat/internal.h"

int ff_psx_header(AVFormatContext *s, PsxHeader *read)
{
    PsxInput input = { .format = s, .error = AVERROR_INVALIDDATA };
    if (!read((uintptr_t)&input))
        return input.error;
    avpriv_set_pts_info(input.stream, 64, 1, input.stream->codecpar->sample_rate);
    return 0;
}

int ff_psx_packet(AVFormatContext *s, AVPacket *p, PsxPacket *read)
{
    PsxInput input = { .format = s, .stream = s->streams[0], .packet = p };
    uint64_t result;
    return read((uintptr_t)&input, &result) ? (int)(int64_t)result : AVERROR_BUG;
}

bool ff_vive_psx_new_audio(uint64_t ref)
{
    PsxInput *input = psx_input(ref);
    input->stream = avformat_new_stream(input->format, NULL);
    if (!input->stream) {
        input->error = AVERROR(ENOMEM);
        return false;
    }
    input->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    return true;
}

bool ff_vive_psx_audio(uint64_t ref, uint64_t codec, uint64_t channels,
                       uint64_t rate, uint64_t align)
{
    static const enum AVCodecID codecs[] = {
        AV_CODEC_ID_ADPCM_PSX, AV_CODEC_ID_PCM_S16LE_PLANAR, AV_CODEC_ID_MP3
    };
    AVCodecParameters *par = psx_input(ref)->stream->codecpar;
    par->codec_id = codecs[codec];
    par->ch_layout.nb_channels = (int)channels;
    par->sample_rate = (int)rate;
    par->block_align = (int)align;
    return true;
}

bool ff_vive_psx_duration(uint64_t ref, uint64_t samples)
{
    psx_input(ref)->stream->duration = (int64_t)samples;
    return true;
}

bool ff_vive_psx_stereo(uint64_t ref)
{
    psx_input(ref)->stream->codecpar->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_STEREO;
    return true;
}

bool ff_vive_psx_start_time(uint64_t ref, uint64_t samples)
{
    psx_input(ref)->stream->start_time = (int64_t)samples;
    return true;
}

bool ff_vive_psx_frame_samples(uint64_t ref, uint64_t size, uint64_t *samples)
{
    *samples = av_get_audio_frame_duration2(psx_input(ref)->stream->codecpar, (int)size);
    return true;
}

bool ff_vive_psx_raw_parser(uint64_t ref)
{
    ffstream(psx_input(ref)->stream)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool ff_vive_psx_unknown_codec(uint64_t ref, uint64_t codec)
{
    PsxInput *input = psx_input(ref);
    avpriv_request_sample(input->format, "codec %X", (unsigned)codec);
    input->error = AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_psx_channel_limit(uint64_t *count)
{
    *count = FF_SANE_NB_CHANNELS;
    return true;
}

bool ff_vive_psx_size(uint64_t ref, uint64_t *available, uint64_t *size)
{
    AVIOContext *io = psx_input(ref)->format->pb;
    *available = io->seekable & AVIO_SEEKABLE_NORMAL;
    *size = *available ? avio_size(io) : 0;
    return true;
}

bool ff_vive_psx_read32(uint64_t ref, uint64_t big, uint64_t *value)
{
    AVIOContext *io = psx_input(ref)->format->pb;
    *value = big ? avio_rb32(io) : avio_rl32(io);
    return true;
}

bool ff_vive_psx_read16be(uint64_t ref, uint64_t *value)
{
    *value = avio_rb16(psx_input(ref)->format->pb);
    return true;
}

bool ff_vive_psx_skip(uint64_t ref, uint64_t count)
{
    avio_skip(psx_input(ref)->format->pb, (int64_t)count);
    return true;
}

bool ff_vive_psx_seek(uint64_t ref, uint64_t pos, uint64_t *result)
{
    *result = avio_seek(psx_input(ref)->format->pb, (int64_t)pos, SEEK_SET);
    return true;
}

bool ff_vive_psx_tell(uint64_t ref, uint64_t *pos)
{
    *pos = avio_tell(psx_input(ref)->format->pb);
    return true;
}

bool ff_vive_psx_stream_block(uint64_t ref, uint64_t *align, uint64_t *channels)
{
    AVCodecParameters *par = psx_input(ref)->stream->codecpar;
    *align = par->block_align;
    *channels = par->ch_layout.nb_channels;
    return true;
}

bool ff_vive_psx_get_packet(uint64_t ref, uint64_t size, uint64_t *status)
{
    PsxInput *input = psx_input(ref);
    *status = av_get_packet(input->format->pb, input->packet, (int)size);
    return true;
}

bool ff_vive_psx_packet_stream(uint64_t ref, uint64_t stream)
{
    psx_input(ref)->packet->stream_index = (int)stream;
    return true;
}

bool ff_vive_psx_clear_corrupt(uint64_t ref)
{
    psx_input(ref)->packet->flags &= ~AV_PKT_FLAG_CORRUPT;
    return true;
}

bool ff_vive_psx_eof(uint64_t ref, uint64_t *ended)
{
    *ended = avio_feof(psx_input(ref)->format->pb);
    return true;
}

bool ff_vive_psx_eof_status(uint64_t *status)
{
    *status = AVERROR_EOF;
    return true;
}

bool ff_vive_psx_new_packet(uint64_t ref, uint64_t size, uint64_t *status)
{
    *status = av_new_packet(psx_input(ref)->packet, (int)size);
    return true;
}

bool ff_vive_psx_fill_packet(uint64_t ref, uint64_t offset, uint64_t size, uint64_t *status)
{
    PsxInput *input = psx_input(ref);
    *status = ffio_read_size(input->format->pb, input->packet->data + offset, (int)size);
    return true;
}

bool ff_vive_psx_packet_pos(uint64_t ref, uint64_t pos)
{
    psx_input(ref)->packet->pos = (int64_t)pos;
    return true;
}

bool ff_vive_psx_update_dts(uint64_t ref, uint64_t samples)
{
    PsxInput *input = psx_input(ref);
    avpriv_update_cur_dts(input->format, input->stream, (int64_t)samples);
    return true;
}
