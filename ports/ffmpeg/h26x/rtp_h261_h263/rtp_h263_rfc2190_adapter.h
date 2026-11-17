/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rtp_h261_h263.h"

void ff_rtp_send_h263_rfc2190(AVFormatContext *ctx, const uint8_t *data, int size,
                              const uint8_t *info, int info_size)
{
    RTPMuxContext *s = ctx->priv_data;
    PutBitContext writer;
    vive_rtp_h263_rfc2190(data, size ? (size_t)size + AV_INPUT_BUFFER_PADDING_SIZE : 0,
                          info, FFMAX(info_size, 0), s->buf, s->max_payload_size,
                          (uintptr_t)ctx, (uintptr_t)&writer, size);
}
