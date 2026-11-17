/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_RTP_LEGACY_SESSION_H
#define FF_VIVE_RTP_LEGACY_SESSION_H
#include "vive_rtp_legacy_receive.h"
#include "libavcodec/get_bits.h"
#include "libavformat/avio_internal.h"

typedef struct FFViveLegacyReceive {
    AVFormatContext *format;
    AVStream *stream;
    AVPacket *packet;
    const uint8_t *input;
    int size;
    uint32_t *clock;
    uint16_t seq;
    int flags;
    PayloadContext *context;
    AVIOContext **buf;
    uint8_t *last;
    int *bits;
    uint32_t *stored;
    int *modern;
    GetBitContext reader;
} FFViveLegacyReceive;

static inline int receive_legacy_picture(FFViveLegacyReceive *job, int h263)
{
    uint64_t status;
    size_t padded = job->size > 0 ? (size_t)job->size + AV_INPUT_BUFFER_PADDING_SIZE : 0;
    if (!vive_rtp_legacy_receive(job->input, padded, (uintptr_t)job, job->size, *job->clock,
                                 !!(job->flags & RTP_FLAG_MARKER), h263, &status))
        return AVERROR_INVALIDDATA;
    return (int32_t)status;
}
#endif
