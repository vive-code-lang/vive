/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_rtp_h261_h263.h"

void ff_rtp_send_h261(AVFormatContext *ctx, const uint8_t *data, int size)
{
    RTPMuxContext *s = ctx->priv_data;
    vive_rtp_h261_picture(data, size, s->buf, s->max_payload_size, (uintptr_t)ctx, size);
}
