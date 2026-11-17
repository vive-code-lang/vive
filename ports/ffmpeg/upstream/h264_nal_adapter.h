/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_NAL_ADAPTER_H
#define VIVE_H264_NAL_ADAPTER_H

#include "h264_nal.h"

int ff_vive_h2645_nal_length(int width, const uint8_t *buf, int length, int *cursor, void *logctx)
{
    uint64_t end, size, error;
    if (!vive_h264_nal_length(buf, length, *cursor, (int64_t)width, &end, &size, &error))
        return AVERROR_INVALIDDATA;
    *cursor = end;
    if (error == 2)
        av_log(logctx, AV_LOG_ERROR, "Invalid NAL unit size (%d > %d).\n", (int)(int32_t)size, length - *cursor);
    return error ? AVERROR_INVALIDDATA : (int)size;
}


/* The FFmpeg caller owns the input and the RBSP workspace. Keep the original
 * source pointer for a borrowed NAL after the Surface call returns. */
typedef struct FFViveExtract {
    const uint8_t *src;
    H2645RBSP *rbsp;
    H2645NAL *nal;
} FFViveExtract;

static FFViveExtract *vive_extract_job(uint64_t handle)
{
    return (FFViveExtract *)(uintptr_t)handle;
}

bool ff_vive_nal_borrow(uint64_t handle, uint64_t size)
{
    FFViveExtract *job = vive_extract_job(handle);
    job->nal->data = job->nal->raw_data = job->src;
    job->nal->size = job->nal->raw_size = size;
    return true;
}

bool ff_vive_nal_positions(uint64_t handle, uint64_t capacity, uint64_t visited)
{
    H2645NAL *nal = vive_extract_job(handle)->nal;
    nal->skipped_bytes = visited;
    int ret = av_reallocp_array(&nal->skipped_bytes_pos, capacity, sizeof(*nal->skipped_bytes_pos));
    nal->skipped_bytes_pos_size = ret < 0 ? 0 : capacity;
    return ret >= 0;
}

bool ff_vive_nal_unpack(uint64_t handle, uint64_t raw, uint64_t size,
                        uint64_t track, uint64_t skipped, uint64_t *wrote)
{
    FFViveExtract *job = vive_extract_job(handle);
    uint8_t *dst = job->rbsp->rbsp_buffer + job->rbsp->rbsp_buffer_size;
    uint8_t *positions = (uint8_t *)job->nal->skipped_bytes_pos;
    return vive_h264_nal_unpack(job->src, raw, dst, size, positions, skipped * sizeof(int), track, wrote);
}

bool ff_vive_nal_native_position(uint64_t handle, uint64_t index)
{
    int *slot = &vive_extract_job(handle)->nal->skipped_bytes_pos[index];
    *slot = AV_RL32(slot);
    return true;
}

bool ff_vive_nal_publish(uint64_t handle, uint64_t raw, uint64_t size, uint64_t skipped)
{
    FFViveExtract *job = vive_extract_job(handle);
    H2645NAL *nal = job->nal;
    uint8_t *dst = job->rbsp->rbsp_buffer + job->rbsp->rbsp_buffer_size;
    memset(dst + size, 0, AV_INPUT_BUFFER_PADDING_SIZE);
    nal->raw_data = job->src;
    nal->data = dst;
    nal->raw_size = raw;
    nal->size = size;
    nal->skipped_bytes = skipped;
    job->rbsp->rbsp_buffer_size += raw;
    return true;
}

static int vive_extract_rbsp(const uint8_t *src, int length, H2645RBSP *rbsp,
                             H2645NAL *nal, int small_padding)
{
    FFViveExtract job = { src, rbsp, nal };
    uint64_t plan, result;
    nal->skipped_bytes = 0;
    if (length < 0 || !vive_h264_nal_plan(src, length, &plan) ||
        !vive_h264_nal_materialize(src, length, (uintptr_t)&job, plan, small_padding,
                                   rbsp->rbsp_buffer_size, rbsp->rbsp_buffer_alloc_size,
                                   AV_INPUT_BUFFER_PADDING_SIZE, !!nal->skipped_bytes_pos,
                                   nal->skipped_bytes_pos_size, HAVE_BIGENDIAN, AVERROR(ENOMEM),
                                   AVERROR_INVALIDDATA, &result))
        return AVERROR_INVALIDDATA;
    return (int)(int64_t)result;
}

#endif
