/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "dts.h"

static IEC61937Context *spdif_dts_context(uint64_t handle)
{
    return ((AVFormatContext *)(uintptr_t)handle)->priv_data;
}

bool ff_vive_spdif_dts_config(uint64_t handle, uint64_t *rate, uint64_t *fallback,
                              uint64_t *skip, uint64_t *outgoing)
{
    const IEC61937Context *c = spdif_dts_context(handle);
    *rate = c->dtshd_rate;
    *fallback = c->dtshd_fallback;
    *skip = c->dtshd_skip;
    *outgoing = c->out_bytes;
    return true;
}

bool ff_vive_spdif_dts_swap(uint64_t handle)
{
    spdif_dts_context(handle)->extra_bswap = 1;
    return true;
}

bool ff_vive_spdif_dts_burst(uint64_t handle, uint64_t kind, uint64_t period)
{
    IEC61937Context *c = spdif_dts_context(handle);
    c->data_type = kind;
    c->pkt_offset = period;
    return true;
}

bool ff_vive_spdif_dts_lengths(uint64_t handle, uint64_t bytes, uint64_t code)
{
    IEC61937Context *c = spdif_dts_context(handle);
    c->out_bytes = bytes;
    c->length_code = code;
    return true;
}

bool ff_vive_spdif_dts_countdown(uint64_t handle, uint64_t skip)
{
    spdif_dts_context(handle)->dtshd_skip = skip;
    return true;
}

bool ff_vive_spdif_dts_nopreamble(uint64_t handle)
{
    spdif_dts_context(handle)->use_preamble = 0;
    return true;
}

bool ff_vive_spdif_dts_output(uint64_t handle, const uint8_t *data, size_t available,
                              uint64_t count, uint64_t *status)
{
    IEC61937Context *c = spdif_dts_context(handle);
    av_fast_malloc(&c->hd_buf[0], &c->hd_buf_size, c->out_bytes);
    if (!c->hd_buf[0]) {
        *status = AVERROR(ENOMEM);
        return true;
    }
    c->out_buf = c->hd_buf[0];
    *status = vive_spdif_dts_payload(data, available, c->hd_buf[0], c->out_bytes, count)
            ? 0 : AVERROR_INVALIDDATA;
    return true;
}

bool ff_vive_spdif_dts_notice(uint64_t handle, uint64_t reason, uint64_t a, uint64_t b, uint64_t c)
{
    AVFormatContext *s = (AVFormatContext *)(uintptr_t)handle;
    switch (reason) {
    case 0: av_log(s, AV_LOG_ERROR, "HD mode not supported for this format\n"); break;
    case 1: av_log(s, AV_LOG_ERROR, "Unknown DTS sample rate for HD\n"); break;
    case 2: av_log(s, AV_LOG_ERROR, "Specified HD rate of %d Hz would require an impossible repetition "
                   "period of %d for the current DTS stream (blocks = %d, sample rate = %d)\n",
                   spdif_dts_context(handle)->dtshd_rate, (int)a, (int)b, (int)c); break;
    case 3: av_log(s, AV_LOG_WARNING, "DTS-HD bitrate too high, temporarily sending core only\n"); break;
    case 4: av_log(s, AV_LOG_ERROR, "stray DTS-HD frame\n"); break;
    case 5: av_log(s, AV_LOG_ERROR, "bad DTS syncword 0x%"PRIx32"\n", (uint32_t)a); break;
    case 6: av_log(s, AV_LOG_ERROR, "%i samples in DTS frame not supported\n", (int)a); break;
    case 7: avpriv_request_sample(s, "Unrecognized large DTS frame"); break;
    }
    return true;
}

bool ff_vive_spdif_dts_errors(uint64_t *invalid, uint64_t *corrupt, uint64_t *unsupported)
{
    *invalid = AVERROR(EINVAL);
    *corrupt = AVERROR_INVALIDDATA;
    *unsupported = AVERROR(ENOSYS);
    return true;
}

static int spdif_header_dts(AVFormatContext *s, AVPacket *pkt)
{
    size_t available = pkt->size > 0 ? (size_t)pkt->size : 0;
    if (pkt->buf) {
        uintptr_t start = (uintptr_t)pkt->buf->data, current = (uintptr_t)pkt->data;
        if (current >= start && current - start <= pkt->buf->size)
            available = FFMAX(available, pkt->buf->size - (current - start));
    }
    uint64_t status;
    return vive_spdif_dts_header((uintptr_t)s, pkt->data, available, pkt->size, &status)
         ? (int)status : AVERROR_INVALIDDATA;
}
