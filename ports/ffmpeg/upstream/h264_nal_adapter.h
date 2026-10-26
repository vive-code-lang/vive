#ifndef VIVE_H264_NAL_ADAPTER_H
#define VIVE_H264_NAL_ADAPTER_H

#include "h264_nal.h"

/* FFmpeg owns the borrowed-vs-owned pointer choice, optional native int
 * positions, padding for its bitreader and the reusable RBSP allocation. */
static int vive_extract_rbsp(const uint8_t *src, int length, H2645RBSP *rbsp,
                             H2645NAL *nal, int small_padding)
{
    uint64_t plan, wrote;
    if (length < 0 || !vive_h264_nal_plan(src, length, &plan))
        return AVERROR_INVALIDDATA;
    int raw = (int)(uint32_t)plan, size = (int)(plan >> 32);
    int skipped = raw - size, track = nal->skipped_bytes_pos != NULL;

    if (small_padding && !skipped) {
        nal->data = nal->raw_data = src;
        nal->size = nal->raw_size = raw;
        nal->skipped_bytes = 0;
        return raw;
    }

    int used = rbsp->rbsp_buffer_size;
    if (used < 0 || used > rbsp->rbsp_buffer_alloc_size)
        return AVERROR_INVALIDDATA;
    int room = rbsp->rbsp_buffer_alloc_size - used;
    if (raw > room || size > room - AV_INPUT_BUFFER_PADDING_SIZE)
        return AVERROR_INVALIDDATA;

    uint8_t *dst = rbsp->rbsp_buffer + used;
    if (!skipped) {
        if (size)
            memcpy(dst, src, size);
    } else {
        if (track && skipped > nal->skipped_bytes_pos_size) {
            int capacity = FFMAX(nal->skipped_bytes_pos_size, 1);
            while (capacity < skipped)
                capacity *= 2;
            if (av_reallocp_array(&nal->skipped_bytes_pos, capacity, sizeof(*nal->skipped_bytes_pos)) < 0) {
                nal->skipped_bytes_pos_size = 0;
                return AVERROR(ENOMEM);
            }
            nal->skipped_bytes_pos_size = capacity;
        }
        uint8_t *positions = (uint8_t *)nal->skipped_bytes_pos;
        if (!vive_h264_nal_unpack(src, raw, dst, size, positions,
                                  track ? (size_t)skipped * 4 : 0, track, &wrote) || wrote != size)
            return AVERROR_INVALIDDATA;
#if HAVE_BIGENDIAN
        for (int i = 0; track && i < skipped; ++i)
            nal->skipped_bytes_pos[i] = AV_RL32(positions + 4 * (size_t)i);
#endif
    }
    memset(dst + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    nal->raw_data = src;
    nal->data = dst;
    nal->raw_size = raw;
    nal->size = size;
    nal->skipped_bytes = track ? skipped : 0;
    rbsp->rbsp_buffer_size += raw;
    return raw;
}

#endif

