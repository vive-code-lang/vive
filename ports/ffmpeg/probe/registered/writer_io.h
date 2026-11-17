/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_WRITER_IO_H
#define VIVE_FFPROBE_WRITER_IO_H
#include <vive_ffprobe.h>
#include <limits.h>
#include "fftools/textformat/tf_internal.h"

/* The native writer offers a NUL string, byte and printf interface. Its
 * printf precision is an int; Vive's borrowed slices have size_t lengths. */
bool ff_vive_writer_literal(uint64_t address, const uint8_t *bytes, size_t size)
{
    AVTextFormatContext *out=(AVTextFormatContext *)(uintptr_t)address;
    while (size > INT_MAX) {
        writer_printf(out, "%.*s", INT_MAX, (const char *)bytes);
        bytes+=INT_MAX; size-=INT_MAX;
    }
    if (size==1) writer_w8(out, *bytes);
    else if (size) writer_printf(out, "%.*s", (int)size, (const char *)bytes);
    return true;
}
bool ff_vive_writer_chunk(uint64_t out, uint8_t *bytes, size_t capacity, uint64_t count)
{ return ff_vive_writer_literal(out, bytes, count); }
#endif
