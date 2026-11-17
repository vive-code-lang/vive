/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "rtp_legacy_session.h"

static av_cold void h261_close_context(PayloadContext *data)
{
    vive_rtp_legacy_close(data ? (uintptr_t)&data->buf : 0);
}

static int h261_handle_packet(AVFormatContext *fmt, PayloadContext *data, AVStream *stream,
                              AVPacket *pkt, uint32_t *clock, const uint8_t *buf, int size,
                              uint16_t seq, int flags)
{
    FFViveLegacyReceive job = { .format = fmt, .stream = stream, .packet = pkt, .input = buf,
                                .size = size, .clock = clock, .seq = seq, .flags = flags, .context = data,
                                .buf = &data->buf, .last = &data->endbyte, .bits = &data->endbyte_bits,
                                .stored = &data->timestamp };
    return receive_legacy_picture(&job, 0);
}
