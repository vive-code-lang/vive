/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bext_abi.h"

static AVFormatContext *wb_context(uint64_t ctx) { return (AVFormatContext *)(uintptr_t)ctx; }

bool ff_vive_wb_start(uint64_t ctx, uint64_t *start)
{
    *start = ff_start_tag(wb_context(ctx)->pb, "bext");
    return true;
}

bool ff_vive_wb_end(uint64_t ctx, uint64_t start)
{
    ff_end_tag(wb_context(ctx)->pb, start);
    return true;
}

bool ff_vive_wb_lookup(uint64_t ctx, const uint8_t *key, size_t key_len, uint64_t kind, uint64_t width)
{
    const AVDictionaryEntry *entry = av_dict_get(wb_context(ctx)->metadata, (const char *)key, NULL, 0);
    const char *text = entry ? entry->value : "";
    return vive_wav_bext_value(ctx, kind, width, !!entry, (const uint8_t *)text, entry ? strlen(text) + 1 : 0);
}

bool ff_vive_wb_bytes(uint64_t ctx, const uint8_t *data, size_t len)
{
    avio_write(wb_context(ctx)->pb, data, len);
    return true;
}

bool ff_vive_wb_fill(uint64_t ctx, uint64_t size)
{
    ffio_fill(wb_context(ctx)->pb, 0, (int64_t)size);
    return true;
}

bool ff_vive_wb_le64(uint64_t ctx, uint64_t value) { avio_wl64(wb_context(ctx)->pb, value); return true; }
bool ff_vive_wb_le16(uint64_t ctx, uint64_t value) { avio_wl16(wb_context(ctx)->pb, value); return true; }
bool ff_vive_wb_be64(uint64_t ctx, uint64_t value) { avio_wb64(wb_context(ctx)->pb, value); return true; }

bool ff_vive_wb_range(uint64_t ctx)
{
    errno = ERANGE;
    return true;
}
