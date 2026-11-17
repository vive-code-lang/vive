/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_WRITER_IO_H
#define VIVE_FFPROBE_WRITER_IO_H
#include <vive_ffprobe.h>
#include <limits.h>
#include "fftools/textformat/tf_internal.h"

/* Built-in writers consume borrowed slices directly. A custom writer may
 * implement the original NUL string and printf operations alone. */
bool ff_vive_writer_literal(uint64_t address, const uint8_t *bytes, size_t size)
{
    AVTextFormatContext *out=(AVTextFormatContext *)(uintptr_t)address;
    if (size == 1) { writer_w8(out, *bytes); return true; }
    while (size) {
        int chunk = size > INT_MAX ? INT_MAX : (int)size;
        if (out->writer->writer->writer_write)
            out->writer->writer->writer_write(out->writer, bytes, chunk);
        else
            writer_printf(out, "%.*s", chunk, (const char *)bytes);
        bytes += chunk;
        size -= chunk;
    }
    return true;
}
bool ff_vive_writer_chunk(uint64_t out, uint8_t *bytes, size_t capacity, uint64_t count)
{ return ff_vive_writer_literal(out, bytes, count); }
#endif
