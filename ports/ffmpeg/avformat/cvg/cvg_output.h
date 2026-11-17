/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cvg.h>

static AVFormatContext *cvg_format(uint64_t ref)
{
    return (AVFormatContext *)(uintptr_t)ref;
}

bool ff_vive_cvg_output_params(uint64_t ref, uint64_t *channels, uint64_t *align, uint64_t *rate,
                               uint64_t *skip_rate, uint64_t *can_seek)
{
    AVFormatContext *s = cvg_format(ref);
    ArgoCVGMuxContext *ctx = s->priv_data;
    const AVCodecParameters *par = s->streams[0]->codecpar;
    *channels = par->ch_layout.nb_channels;
    *align = par->block_align;
    *rate = par->sample_rate;
    *skip_rate = ctx->skip_rate_check;
    *can_seek = s->pb->seekable & AVIO_SEEKABLE_NORMAL;
    return true;
}

bool ff_vive_cvg_output_flags(uint64_t ref, uint64_t *loop, uint64_t *reverb)
{
    ArgoCVGMuxContext *ctx = cvg_format(ref)->priv_data;
    *loop = ctx->loop;
    *reverb = ctx->reverb;
    return true;
}

bool ff_vive_cvg_output_state(uint64_t ref, uint64_t *size, uint64_t *checksum)
{
    ArgoCVGMuxContext *ctx = cvg_format(ref)->priv_data;
    *size = ctx->size;
    *checksum = ctx->checksum;
    return true;
}

bool ff_vive_cvg_save_state(uint64_t ref, uint64_t size, uint64_t checksum)
{
    ArgoCVGMuxContext *ctx = cvg_format(ref)->priv_data;
    ctx->size = size;
    ctx->checksum = checksum;
    return true;
}

bool ff_vive_cvg_warning(uint64_t ref, uint64_t reason)
{
    static const char *const messages[] = {
        "CVG files only support 1 channel\n", "Sample rate must be 22050\n",
        "Stream not seekable, unable to write output file\n",
    };
    av_log(cvg_format(ref), AV_LOG_ERROR, "%s", messages[reason]);
    return true;
}

bool ff_vive_cvg_write32(uint64_t ref, uint64_t value)
{
    avio_wl32(cvg_format(ref)->pb, value);
    return true;
}

bool ff_vive_cvg_append(uint64_t ref, const uint8_t *data, size_t size)
{
    avio_write(cvg_format(ref)->pb, data, size);
    return true;
}

bool ff_vive_cvg_rewind(uint64_t ref, uint64_t *result)
{
    *result = avio_seek(cvg_format(ref)->pb, 0, SEEK_SET);
    return true;
}

bool ff_vive_cvg_trace(uint64_t ref, uint64_t size, uint64_t checksum)
{
    AVFormatContext *s = cvg_format(ref);
    av_log(s, AV_LOG_TRACE, "size     = %zu\n", (size_t)size);
    av_log(s, AV_LOG_TRACE, "checksum = %u\n", (unsigned)checksum);
    return true;
}

static int argo_cvg_write_init(AVFormatContext *s)
{
    uint64_t status;
    return vive_cvg_write_init((uintptr_t)s, AVERROR(EINVAL), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int argo_cvg_write_header(AVFormatContext *s)
{
    uint64_t status;
    return vive_cvg_write_header((uintptr_t)s, &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int argo_cvg_write_packet(AVFormatContext *s, AVPacket *pkt)
{
    uint64_t status;
    return vive_cvg_write_packet((uintptr_t)s, pkt->data, pkt->size, AVERROR_INVALIDDATA, &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}

static int argo_cvg_write_trailer(AVFormatContext *s)
{
    uint64_t status;
    return vive_cvg_write_trailer((uintptr_t)s, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
