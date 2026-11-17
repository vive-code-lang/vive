/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_LINE_FORMATS_BUFFER_H
#define VIVE_FFPROBE_LINE_FORMATS_BUFFER_H
#include <line_formats_api.h>
#include <limits.h>

bool ff_vive_line_clear(uint64_t path)
{ av_bprint_clear((AVBPrint *)(uintptr_t)path); return true; }

bool ff_vive_line_append(uint64_t path, const uint8_t *data, size_t size)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)path;
    while (size > UINT_MAX) {
        av_bprint_append_data(b, (const char *)data, UINT_MAX);
        data += UINT_MAX;
        size -= UINT_MAX;
    }
    if (size) av_bprint_append_data(b, (const char *)data, size);
    return true;
}

bool ff_vive_line_append_chunk(uint64_t path, uint8_t *bytes, size_t capacity, uint64_t count)
{ return ff_vive_line_append(path, bytes, count); }

bool ff_vive_line_append_byte(uint64_t path, uint64_t byte)
{ av_bprint_chars((AVBPrint *)(uintptr_t)path, (char)byte, 1); return true; }

bool ff_vive_line_present(uint64_t path, uint64_t *nonempty)
{ *nonempty = ((const AVBPrint *)(uintptr_t)path)->str[0] != 0; return true; }

bool ff_vive_line_emit_path(uint64_t out, uint64_t path)
{
    writer_put_str((AVTextFormatContext *)(uintptr_t)out, ((const AVBPrint *)(uintptr_t)path)->str);
    return true;
}
#endif
