/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_decode_exports.h"

static int wv_dsd_status(WavpackFrameContext *s, bool call, uint64_t status)
{
    return call ? wv_decode_status(s, 1, status, 0, 0, 0) : AVERROR_INVALIDDATA;
}

/* Frame planes were checked against their AVBufferRefs in wavpack_decode_block. */
static int wv_unpack_dsd_copy(WavpackFrameContext *s, uint8_t *left, uint8_t *right)
{
    size_t extent = (size_t)s->samples * 4;
    uint64_t status = 1;
    bool ok = vive_wv_dsd_copy(s->gbyte.buffer, bytestream2_get_bytes_left(&s->gbyte),
                               left, extent, right, right ? extent : 0, s->samples, !!right,
                               s->CRC, s->got_extra_bits, s->crc_extra_bits,
                               s->avctx->err_recognition & AV_EF_CRCCHECK, &status);
    return wv_dsd_status(s, ok, status);
}

static int wv_unpack_dsd_fast(WavpackFrameContext *s, uint8_t *left, uint8_t *right)
{
    size_t extent = (size_t)s->samples * 4;
    uint64_t status = 1;
    bool ok = vive_wv_dsd_fast(s->gbyte.buffer, bytestream2_get_bytes_left(&s->gbyte),
                               left, extent, right, right ? extent : 0,
                               (uint8_t *)s->probabilities, sizeof(s->probabilities),
                               (uint8_t *)s->summed_probabilities, sizeof(s->summed_probabilities),
                               s->value_lookup_buffer, sizeof(s->value_lookup_buffer),
                               (uint8_t *)s->value_lookup_offsets, sizeof(s->value_lookup_offsets), s->samples, !!right,
                               s->CRC, s->got_extra_bits, s->crc_extra_bits,
                               s->avctx->err_recognition & AV_EF_CRCCHECK, &status);
    return wv_dsd_status(s, ok, status);
}

static int wv_unpack_dsd_high(WavpackFrameContext *s, uint8_t *left, uint8_t *right)
{
    size_t extent = (size_t)s->samples * 4;
    uint64_t status = 1;
    bool ok = vive_wv_dsd_high(s->gbyte.buffer, bytestream2_get_bytes_left(&s->gbyte),
                               left, extent, right, right ? extent : 0,
                               (uint8_t *)s->ptable, sizeof(s->ptable), s->samples, !!right,
                               s->CRC, s->got_extra_bits, s->crc_extra_bits,
                               s->avctx->err_recognition & AV_EF_CRCCHECK, &status);
    return wv_dsd_status(s, ok, status);
}
