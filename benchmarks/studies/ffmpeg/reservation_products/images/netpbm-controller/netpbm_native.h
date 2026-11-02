/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/buffer_internal.h"
#include "libavutil/imgutils.h"
#include "libavutil/pixdesc.h"

static int netpbm_native_packet(const AVPacket *packet)
{
    if (!packet->buf)
        return 1;
    size_t first = (uintptr_t)packet->data - (uintptr_t)packet->buf->data;
    return first <= packet->buf->size && (size_t)packet->size <= packet->buf->size - first;
}

static int netpbm_native_height(const AVFrame *frame, int plane)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(frame->format);
    return plane == 1 || plane == 2 ? AV_CEIL_RSHIFT(frame->height, desc->log2_chroma_h) : frame->height;
}

static int netpbm_native_rows(const AVFrame *frame, const AVPacket *packet, int plane, int stride)
{
    int rows = netpbm_native_height(frame, plane);
    int width = av_image_get_linesize(frame->format, frame->width, plane);
    uintptr_t first = (uintptr_t)frame->data[plane];
    uintptr_t last = first + (intptr_t)(rows - 1) * stride;
    uintptr_t low = FFMIN(first, last), high = FFMAX(first, last) + width;
    if (packet) {
        uintptr_t start = (uintptr_t)packet->data;
        size_t length = packet->size;
        if (packet->buf) {
            size_t offset = start - (uintptr_t)packet->buf->data;
            length = FFMIN(packet->buf->size - offset, length + AV_INPUT_BUFFER_PADDING_SIZE);
        }
        if (length && start < high && start + length > low) {
            for (int y = 0; y < rows; y++) {
                uintptr_t row = first + (intptr_t)y * stride;
                if (start < row + width && row < start + length)
                    return 0;
            }
        }
    }
    for (int i = 0; i < AV_NUM_DATA_POINTERS + frame->nb_extended_buf; i++) {
        AVBufferRef *ref = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (ref && !(packet && (ref->buffer->flags & AV_BUFFER_FLAG_READONLY))) {
            size_t offset = low - (uintptr_t)ref->data;
            if (offset <= ref->size && high - low <= ref->size - offset)
                return 1;
        }
    }
    return 0;
}

static int netpbm_native_prepare(AVFrame *frame, AVPacket *packet, int bit_writer)
{
    if (bit_writer && llabs((int64_t)frame->linesize[0]) < av_image_get_linesize(frame->format, frame->width, 0))
        return AVERROR_INVALIDDATA;
    for (int i = 0; i < av_pix_fmt_count_planes(frame->format); i++) {
        int stride = frame->linesize[i];
        if (frame->format == AV_PIX_FMT_GRAYF32 || frame->format == AV_PIX_FMT_GBRPF32) {
            if (!netpbm_native_rows(frame, NULL, i, stride))
                return AVERROR_INVALIDDATA;
            stride = stride / 4 * 4;
        } else if (i && frame->format == AV_PIX_FMT_YUV420P16) {
            stride = stride / 2 * 2;
        }
        if (!netpbm_native_rows(frame, packet, i, stride))
            return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int netpbm_native_snapshot(AVFrame *frame)
{
    if (av_frame_is_writable(frame))
        return 0;
    AVFrame *copy = av_frame_alloc();
    if (!copy)
        return AVERROR(ENOMEM);
    copy->width = frame->width;
    copy->height = frame->height;
    copy->format = frame->format;
    int ret = av_frame_copy_props(copy, frame);
    for (int i = 0; i < av_pix_fmt_count_planes(frame->format) && ret >= 0; i++) {
        int rows = netpbm_native_height(frame, i);
        int width = av_image_get_linesize(frame->format, frame->width, i);
        int stride = frame->linesize[i];
        size_t distance = (uint64_t)(rows - 1) * llabs((int64_t)stride);
        if (!netpbm_native_rows(frame, NULL, i, stride)) {
            ret = AVERROR_INVALIDDATA;
            break;
        }
        copy->buf[i] = av_buffer_allocz(distance + width + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!copy->buf[i]) {
            ret = AVERROR(ENOMEM);
            break;
        }
        copy->data[i] = copy->buf[i]->data + (stride < 0 ? distance : 0);
        copy->linesize[i] = stride;
        for (int y = 0; y < rows; y++)
            memcpy(copy->data[i] + (intptr_t)y * stride, frame->data[i] + (intptr_t)y * stride, width);
    }
    if (ret >= 0) {
        av_frame_unref(frame);
        av_frame_move_ref(frame, copy);
    }
    av_frame_free(&copy);
    return ret;
}
