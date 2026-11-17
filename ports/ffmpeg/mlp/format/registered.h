/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_format_exports.h"

static AVFormatContext *mlp_format_context(uint64_t h) { return (void *)(uintptr_t)h; }
bool ff_vive_mlp_format_audio(uint64_t h, uint64_t *status)
{
    *status = ff_raw_audio_read_header(mlp_format_context(h));
    return true;
}
bool ff_vive_mlp_format_seekback(uint64_t h, uint64_t bytes, uint64_t *status)
{
    *status = ffio_ensure_seekback(mlp_format_context(h)->pb, bytes);
    return true;
}
bool ff_vive_mlp_format_read(uint64_t h, uint8_t *dst, size_t bytes, uint64_t *count)
{
    *count = avio_read(mlp_format_context(h)->pb, dst, bytes);
    return true;
}
bool ff_vive_mlp_format_clock(uint64_t h, uint64_t rate)
{
    avpriv_set_pts_info(mlp_format_context(h)->streams[0], 64, 1, rate);
    return true;
}
bool ff_vive_mlp_format_rewind(uint64_t h, uint64_t count)
{
    avio_seek(mlp_format_context(h)->pb, -(int64_t)count, SEEK_CUR);
    return true;
}
static int mlp_thd_probe(const AVProbeData *probe, uint32_t sync)
{
    uint64_t score;
    return vive_mlp_format_probe(probe->buf, probe->buf_size, sync, AVPROBE_SCORE_MAX, &score) ? score : 0;
}
static int mlp_read_header(AVFormatContext *s)
{
    uint8_t prefix[10];
    uint64_t status;
    return vive_mlp_format_header((uintptr_t)s, prefix, sizeof(prefix), &status) ? (int)status : AVERROR_INVALIDDATA;
}
