/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "rtp_legacy_session.h"

static FFViveLegacyReceive *recv_legacy(uint64_t job)
{
    return (FFViveLegacyReceive *)(uintptr_t)job;
}

bool ff_vive_lr_state(uint64_t job, uint64_t *open, uint64_t *clock, uint64_t *byte,
                      uint64_t *bits, uint64_t *modern)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    *open = *s->buf != NULL;
    *clock = *s->stored;
    *byte = *s->last;
    *bits = (uint32_t)*s->bits;
    *modern = s->modern && *s->modern;
    return true;
}

bool ff_vive_lr_tail(uint64_t job, uint64_t byte, uint64_t bits)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    *s->last = byte;
    *s->bits = (int32_t)bits;
    return true;
}

bool ff_vive_lr_release(uint64_t owner)
{
    ffio_free_dyn_buf((AVIOContext **)(uintptr_t)owner);
    return true;
}

bool ff_vive_lr_discard(uint64_t job)
{
    ffio_free_dyn_buf(recv_legacy(job)->buf);
    return true;
}

bool ff_vive_lr_open(uint64_t job, uint64_t *ret)
{
    *ret = (uint32_t)avio_open_dyn_buf(recv_legacy(job)->buf);
    return true;
}

bool ff_vive_lr_timestamp(uint64_t job, uint64_t clock)
{
    *recv_legacy(job)->stored = clock;
    return true;
}

bool ff_vive_lr_append(uint64_t job, uint64_t at, uint64_t size)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    avio_write(*s->buf, s->input + at, size);
    return true;
}

bool ff_vive_lr_byte(uint64_t job, uint64_t value)
{
    avio_w8(*recv_legacy(job)->buf, value);
    return true;
}

bool ff_vive_lr_finalize(uint64_t job, uint64_t *ret)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    *ret = (uint32_t)ff_rtp_finalize_packet(s->packet, s->buf, s->stream->index);
    return true;
}

bool ff_vive_lr_key(uint64_t job)
{
    recv_legacy(job)->packet->flags |= AV_PKT_FLAG_KEY;
    return true;
}

bool ff_vive_lr_detect(uint64_t job)
{
    *recv_legacy(job)->modern = 1;
    return true;
}

bool ff_vive_lr_plus(uint64_t job, uint64_t *ret)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    *ret = (uint32_t)ff_h263_handle_packet(s->format, s->context, s->stream, s->packet, s->clock,
                                           s->input, s->size, s->seq, s->flags);
    return true;
}

bool ff_vive_lr_diagnostic(uint64_t job, uint64_t tag, uint64_t size, uint64_t header)
{
    AVFormatContext *ctx = recv_legacy(job)->format;
    switch (tag) {
    case 0: av_log(ctx, AV_LOG_ERROR, "Too short RTP/H.261 packet, got %d bytes\n", (int)size); break;
    case 1: av_log(ctx, AV_LOG_ERROR, "Too short H.263 RTP packet: %d\n", (int)size); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Too short H.263 RTP packet: %d bytes, %d header bytes\n",
                   (int)size, (int)header); break;
    case 3: av_log(ctx, AV_LOG_WARNING, "Interpreting H.263 RTP data as RFC 2429/4629 even though "
                                        "signalled with a static payload type.\n"); break;
    case 4: av_log(ctx, AV_LOG_ERROR, "Too short H.263 RTP packet\n"); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Out of memory\n"); break;
    }
    return true;
}

bool ff_vive_lr_error(uint64_t kind, uint64_t *ret)
{
    *ret = (uint32_t)(kind ? AVERROR(EAGAIN) : AVERROR_INVALIDDATA);
    return true;
}

bool ff_vive_lr_bits(uint64_t job, uint64_t at, uint64_t size, uint64_t ebit, uint64_t *ret)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    *ret = (uint32_t)init_get_bits(&s->reader, s->input + at, (int)(size * 8 - ebit));
    return true;
}

bool ff_vive_lr_skip(uint64_t job, uint64_t width)
{
    skip_bits(&recv_legacy(job)->reader, width);
    return true;
}

bool ff_vive_lr_get(uint64_t job, uint64_t width, uint64_t *value)
{
    *value = get_bits(&recv_legacy(job)->reader, (int32_t)width);
    return true;
}

bool ff_vive_lr_left(uint64_t job, uint64_t *left)
{
    *left = (uint32_t)get_bits_left(&recv_legacy(job)->reader);
    return true;
}

bool ff_vive_lr_packet(uint64_t job, uint64_t size, uint64_t *ret)
{
    *ret = (uint32_t)av_new_packet(recv_legacy(job)->packet, size);
    return true;
}

bool ff_vive_lr_fill(uint64_t job, uint64_t at, uint64_t n, uint64_t prefix)
{
    FFViveLegacyReceive *s = recv_legacy(job);
    s->packet->stream_index = s->stream->index;
    return vive_rtp_h263_restore(s->input, s->size, s->packet->data, s->packet->size, at, n, prefix);
}

int ff_h263_handle_packet(AVFormatContext *fmt, PayloadContext *data, AVStream *stream,
                          AVPacket *pkt, uint32_t *clock, const uint8_t *input, int size,
                          uint16_t seq, int flags)
{
    FFViveLegacyReceive job = { .format = fmt, .stream = stream, .packet = pkt, .input = input,
                                .size = size, .clock = clock, .seq = seq, .flags = flags, .context = data };
    uint64_t status;
    return vive_rtp_h263_modern_packet(input, FFMAX(size, 0), (uintptr_t)&job, &status)
           ? (int32_t)status : AVERROR_INVALIDDATA;
}
