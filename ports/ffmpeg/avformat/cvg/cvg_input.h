/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <psx_callbacks.h>
#include <vive_cvg.h>

bool ff_vive_cvg_read_exact(uint64_t ref, uint8_t *dst, size_t size)
{
    PsxInput *input = psx_input(ref);
    int ret = ffio_read_size(input->format->pb, dst, size);
    if (ret >= 0)
        return true;
    input->error = ret;
    return false;
}

bool ff_vive_cvg_seekable(uint64_t ref, uint64_t *available)
{
    *available = psx_input(ref)->format->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_cvg_header_error(uint64_t ref, uint64_t status)
{
    psx_input(ref)->error = (int)(int64_t)status;
    return false;
}

bool ff_vive_cvg_metadata(uint64_t ref, uint64_t key, uint64_t value)
{
    static const char *const names[] = { "loop", "reverb", "checksum" };
    PsxInput *input = psx_input(ref);
    int ret = av_dict_set_int(&input->stream->metadata, names[key], value, 0);
    if (ret >= 0)
        return true;
    input->error = ret;
    return false;
}

bool ff_vive_cvg_trace_override(uint64_t ref, const uint8_t *base, size_t length)
{
    av_log(psx_input(ref)->format, AV_LOG_TRACE, "found override, name = %.*s\n", (int)length, base);
    return true;
}

bool ff_vive_cvg_fields(uint64_t ref, uint64_t bits, uint64_t bitrate, uint64_t frames, uint64_t samples)
{
    PsxInput *input = psx_input(ref);
    AVStream *st = input->stream;
    st->codecpar->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    st->codecpar->bits_per_coded_sample = bits;
    st->codecpar->bit_rate = bitrate;
    st->start_time = 0;
    st->duration = samples;
    st->nb_frames = frames;
    av_log(input->format, AV_LOG_TRACE, "num blocks = %u\n", (unsigned)frames);
    return true;
}

bool ff_vive_cvg_counts(uint64_t ref, uint64_t *total, uint64_t *current)
{
    ArgoCVGDemuxContext *ctx = psx_input(ref)->format->priv_data;
    *total = ctx->num_blocks;
    *current = ctx->blocks_read;
    return true;
}

bool ff_vive_cvg_set_counts(uint64_t ref, uint64_t total, uint64_t current)
{
    ArgoCVGDemuxContext *ctx = psx_input(ref)->format->priv_data;
    ctx->num_blocks = total;
    ctx->blocks_read = current;
    return true;
}

bool ff_vive_cvg_packet_time(uint64_t ref, uint64_t pts, uint64_t duration)
{
    AVPacket *packet = psx_input(ref)->packet;
    packet->pts = pts;
    packet->duration = duration;
    return true;
}

bool ff_vive_cvg_error(uint64_t invalid_data, uint64_t *status)
{
    *status = invalid_data ? AVERROR_INVALIDDATA : AVERROR(EINVAL);
    return true;
}

static int argo_cvg_probe(const AVProbeData *p)
{
    uint64_t score;
    return vive_cvg_probe(p->buf, p->buf_size, av_match_ext(p->filename, "cvg"), &score) ? score : 0;
}

static bool cvg_open(uint64_t ref)
{
    const char *name = av_basename(psx_input(ref)->format->url);
    uint8_t header[ARGO_CVG_HEADER_SIZE];
    return vive_cvg_header(ref, (const uint8_t *)name, strlen(name), header, sizeof(header));
}

static int argo_cvg_read_header(AVFormatContext *s)
{
    return ff_psx_header(s, cvg_open);
}

static int argo_cvg_read_packet(AVFormatContext *s, AVPacket *p)
{
    return ff_psx_packet(s, p, vive_cvg_packet);
}

static int argo_cvg_seek(AVFormatContext *s, int stream, int64_t pts, int flags)
{
    PsxInput input = { .format = s, .stream = s->streams[0] };
    uint64_t status;
    return vive_cvg_seek((uintptr_t)&input, stream, pts, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
