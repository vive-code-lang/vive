/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rtp_h261_h263.h"
#include "libavcodec/put_bits.h"

const uint8_t *ff_h263_find_resync_marker_reverse(const uint8_t *restrict start, const uint8_t *restrict end)
{
    size_t n = end - start;
    uint64_t split = n;
    vive_rtp_h263_boundary(start, n + 2, 0, n, &split);
    return start + split;
}

void ff_rtp_send_h263(AVFormatContext *ctx, const uint8_t *data, int size)
{
    RTPMuxContext *s = ctx->priv_data;
    vive_rtp_h263_picture(data, size ? (size_t)size + 1 : 0, s->buf, s->max_payload_size,
                          (uintptr_t)ctx, size);
}

static AVFormatContext *legacy_rtp(uint64_t job)
{
    return (AVFormatContext *)(uintptr_t)job;
}

bool ff_vive_rhleg_stamp(uint64_t job)
{
    RTPMuxContext *s = legacy_rtp(job)->priv_data;
    s->timestamp = s->cur_timestamp;
    return true;
}

bool ff_vive_rhleg_emit(uint64_t job, uint64_t length, uint64_t marker)
{
    AVFormatContext *ctx = legacy_rtp(job);
    RTPMuxContext *s = ctx->priv_data;
    ff_rtp_send_data(ctx, s->buf, length, marker);
    return true;
}

bool ff_vive_rhleg_gob_warning(uint64_t job)
{
    av_log(legacy_rtp(job), AV_LOG_WARNING,
           "RTP/H.261 packet not cut at a GOB boundary, not signaled correctly\n");
    return true;
}

bool ff_vive_rhleg_missing_mb(uint64_t job, uint64_t capacity)
{
    av_log(legacy_rtp(job), AV_LOG_ERROR, "Unable to split H.263 packet, use -mb_info %d or -ps 1.\n",
           (int)capacity);
    return true;
}

bool ff_vive_rhleg_start_bits(uint64_t job, uint64_t writer)
{
    RTPMuxContext *s = legacy_rtp(job)->priv_data;
    init_put_bits((PutBitContext *)(uintptr_t)writer, s->buf, s->max_payload_size);
    return true;
}

bool ff_vive_rhleg_put(uint64_t writer, uint64_t width, uint64_t value)
{
    put_bits((PutBitContext *)(uintptr_t)writer, width, (BitBuf)value);
    return true;
}

bool ff_vive_rhleg_flush_bits(uint64_t writer)
{
    flush_put_bits((PutBitContext *)(uintptr_t)writer);
    return true;
}
