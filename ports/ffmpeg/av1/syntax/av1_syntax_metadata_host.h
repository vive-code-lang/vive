/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_METADATA_HOST_H
#define VIVE_AV1_SYNTAX_METADATA_HOST_H
#include "av1_syntax_metadata_api.h"

#if CBS_AV1_OBU_METADATA
bool AV1_META_SEQUENCE(uint64_t address, uint64_t *width_minus_one, uint64_t *height_minus_one)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
    CodedBitstreamAV1Context *priv = job->ctx->priv_data;
    if (!priv->sequence_header) {
        av_log(job->ctx->log_ctx, AV_LOG_ERROR, "No sequence header available: "
               "unable to parse scalability metadata.\n");
        job->error = AVERROR_INVALIDDATA;
        return false;
    }
    *width_minus_one  = priv->sequence_header->max_frame_width_minus_1;
    *height_minus_one = priv->sequence_header->max_frame_height_minus_1;
    return true;
}

#endif

#if CBS_AV1_OBU_METADATA || CBS_AV1_OBU_PADDING
static bool av1_metadata_buffer(AV1SyntaxJob *job, uint8_t **data,
                                AVBufferRef **ref, size_t *size, uint64_t *count)
{
    if (job->gb) {
        int left = get_bits_left(job->gb);
        uint64_t bytes = 0;
        if (left >= 8) {
            int start = get_bits_count(job->gb), shift = start & 7;
            if (!VIVE_CBS_ROOT(av1_syntax_payload_extent)(
                    job->gb->buffer + (start >> 3), ((size_t)left + shift + 7) / 8,
                    shift, left, &bytes)) {
                job->error = AVERROR_BUG;
                return false;
            }
        }
        *size = bytes;
        *ref = av_buffer_alloc(*size);
        if (!*ref) {
            job->error = AVERROR(ENOMEM);
            return false;
        }
        *data = (*ref)->data;
    }
    *count = *size;
    return true;
}

bool AV1_META_STORAGE(uint64_t address, uint64_t field, uint64_t *count)
{
    AV1SyntaxJob *job = (AV1SyntaxJob *)(uintptr_t)address;
#define BUFFER(type) do { \
        type *s = job->record; \
        return av1_metadata_buffer(job, &s->payload, &s->payload_ref, &s->payload_size, count); \
    } while (0)
    switch (field) {
    case 1062: BUFFER(AV1RawMetadataITUTT35);
    case 1090: BUFFER(AV1RawMetadataUnknown);
    case 1091: BUFFER(AV1RawPadding);
    }
#undef BUFFER
    return false;
}
#endif
#endif
