/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILTER_VIEW_H
#define VIVE_FILTER_VIEW_H
#include "libavutil/buffer_internal.h"
#include "vive_filter_planes.h"

typedef struct VivePlaneView {
    uint8_t *top;
    uintptr_t low;
    size_t width, rows;
    int stride;
} VivePlaneView;

enum VivePlaneAccess { VIVE_PLANE_READ, VIVE_PLANE_WRITE, VIVE_PLANE_SERIAL_WRITE };

static inline bool ff_vive_project_plane(VivePlaneView *view, const AVFrame *frame, int p,
                         size_t width, size_t rows, enum VivePlaneAccess access)
{
    const uintptr_t top = (uintptr_t)frame->data[p];
    const int stride = frame->linesize[p];
    const uint64_t pitch = stride < 0 ? -(int64_t)stride : stride;
    if (!width || !rows)
        return true;
    if (!top || (access == VIVE_PLANE_WRITE && rows > 1 && pitch < width))
        return false;
    if (frame->buf[0]) {
        AVBufferRef *owner = ff_vive_plane_owner(frame, p, width, rows, stride);
        if (!owner)
            return false;
        if (access != VIVE_PLANE_READ && (owner->buffer->flags & AV_BUFFER_FLAG_READONLY)) {
            /* A later covering view may carry an independent write grant. */
            for (unsigned i = 0; i < AV_NUM_DATA_POINTERS + (unsigned)frame->nb_extended_buf; i++) {
                AVBufferRef *other = i < AV_NUM_DATA_POINTERS ? frame->buf[i] : frame->extended_buf[i - AV_NUM_DATA_POINTERS];
                if (other && !(other->buffer->flags & AV_BUFFER_FLAG_READONLY) &&
                    ff_vive_fits_plane(other, top, width, rows, stride)) {
                    owner = other;
                    break;
                }
            }
            if (owner->buffer->flags & AV_BUFFER_FLAG_READONLY)
                return false;
        }
    }
    /* Extents are derived from the negotiated int dimensions and int pitch. */
    const uint64_t tail = (rows - 1) * pitch;
    if (stride < 0 ? top < tail : UINTPTR_MAX - top < tail)
        return false;
    const uintptr_t low = stride < 0 ? top - tail : top;
    if (width > UINTPTR_MAX - (low + tail))
        return false;
    *view = (VivePlaneView){ frame->data[p], low, width, rows, stride };
    return true;
}

#endif
