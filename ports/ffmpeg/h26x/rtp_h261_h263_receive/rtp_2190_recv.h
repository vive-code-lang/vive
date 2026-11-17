/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "rtp_legacy_session.h"

static void h263_close_context(PayloadContext *data)
{
    vive_rtp_legacy_close((uintptr_t)&data->buf);
}

static int h263_handle_packet(AVFormatContext *fmt, PayloadContext *data, AVStream *stream, AVPacket *pkt,
                              uint32_t *clock, const uint8_t *buf, int size, uint16_t seq, int flags)
{
    FFViveLegacyReceive job = { .format = fmt, .stream = stream, .packet = pkt, .input = buf,
                                .size = size, .clock = clock, .seq = seq, .flags = flags, .context = data,
                                .buf = &data->buf, .last = &data->endbyte, .bits = &data->endbyte_bits,
                                .stored = &data->timestamp, .modern = &data->newformat };
    return receive_legacy_picture(&job, 1);
}
