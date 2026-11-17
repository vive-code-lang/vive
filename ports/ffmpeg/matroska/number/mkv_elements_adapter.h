/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_ebml.h"

bool ff_vive_mkv_depth_error(uint64_t context, uint64_t maximum)
{
    MatroskaDemuxContext *m = (MatroskaDemuxContext *)(uintptr_t)context;
    av_log(m->ctx, AV_LOG_ERROR, "File moves beyond max. allowed depth (%d)\n", (int)maximum);
    return true;
}

bool ff_vive_mkv_level(uint64_t context, uint64_t index, uint64_t next, uint64_t start, uint64_t length)
{
    MatroskaDemuxContext *m = (MatroskaDemuxContext *)(uintptr_t)context;
    m->num_levels = next;
    m->levels[index].start = start;
    m->levels[index].length = length;
    return true;
}

bool ff_vive_mkv_strdup(uint64_t pointer, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_strdup((const char *)(uintptr_t)pointer);
    return true;
}

bool ff_vive_mkv_malloc(uint64_t length, uint64_t *buffer)
{
    *buffer = (uintptr_t)av_malloc(length);
    return true;
}

bool ff_vive_mkv_free(uint64_t pointer)
{
    av_free((void *)(uintptr_t)pointer);
    return true;
}

bool ff_vive_mkv_string_get(uint64_t slot, uint64_t *pointer)
{
    *pointer = (uintptr_t)*(char **)(uintptr_t)slot;
    return true;
}

bool ff_vive_mkv_string_set(uint64_t slot, uint64_t pointer)
{
    *(char **)(uintptr_t)slot = (char *)(uintptr_t)pointer;
    return true;
}

bool ff_vive_mkv_text_range(uint64_t io, uint64_t buffer, uint64_t size, uint64_t *read)
{
    return vive_mkv_text_bytes(io, (uint8_t *)(uintptr_t)buffer, size + 1, size, read);
}

bool ff_vive_mkv_realloc(uint64_t handle, uint64_t size, uint64_t *result)
{
    EbmlBin *bin = (EbmlBin *)(uintptr_t)handle;
    *result = av_buffer_realloc(&bin->buf, size);
    return true;
}

bool ff_vive_mkv_binary_range(uint64_t io, uint64_t handle, uint64_t size, uint64_t padding,
                              uint64_t pos, uint64_t *read)
{
    EbmlBin *bin = (EbmlBin *)(uintptr_t)handle;
    return vive_mkv_binary_bytes(io, handle, bin->buf->data, size + padding, size, padding, pos, read);
}

bool ff_vive_mkv_bin_set(uint64_t handle, uint64_t size, uint64_t pos)
{
    EbmlBin *bin = (EbmlBin *)(uintptr_t)handle;
    bin->data = bin->buf->data;
    bin->size = size;
    bin->pos = pos;
    return true;
}

bool ff_vive_mkv_bin_clear(uint64_t handle)
{
    EbmlBin *bin = (EbmlBin *)(uintptr_t)handle;
    av_buffer_unref(&bin->buf);
    bin->data = NULL;
    bin->size = 0;
    return true;
}

bool ff_vive_mkv_span(uint64_t io, uint8_t *dst, size_t size, uint64_t *read)
{
    *read = avio_read((AVIOContext *)(uintptr_t)io, dst, size);
    return true;
}

static int mkv_element_number(MatroskaDemuxContext *m, AVIOContext *pb, unsigned is_signed, uint64_t *number)
{
    uint64_t status, value;
    if (!vive_mkv_element_number((uintptr_t)m->ctx, (uintptr_t)pb, is_signed, AVERROR_INVALIDDATA,
                                 AVERROR(EIO), AVERROR_EOF, EBML_UNKNOWN_LENGTH, &status, &value))
        return AVERROR_BUG;
    if ((int64_t)status > 0)
        *number = value;
    return (int)(int64_t)status;
}

static int mkv_scalar(AVIOContext *pb, int size, unsigned kind, uint64_t fallback, uint64_t *bits)
{
    uint64_t status, value;
    if (!vive_mkv_scalar((uintptr_t)pb, size, kind, fallback, NEEDS_CHECKING,
                         AVERROR_INVALIDDATA, &status, &value))
        return AVERROR_BUG;
    if ((int64_t)status >= 0)
        *bits = value;
    return (int)(int64_t)status;
}
