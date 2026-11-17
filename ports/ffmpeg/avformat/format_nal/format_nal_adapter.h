/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_format_nal.h>

typedef struct FormatNAL {
    AVIOContext *out;
    NALUList *list;
    const NALUList *input_list;
    const uint8_t *src;
} FormatNAL;

bool ff_vive_format_nal_length(uint64_t job, uint64_t n)
{
    avio_wb32(((FormatNAL *)(uintptr_t)job)->out, n);
    return true;
}

bool ff_vive_format_nal_write(uint64_t job, uint64_t offset, uint64_t n)
{
    FormatNAL *f = (FormatNAL *)(uintptr_t)job;
    avio_write(f->out, f->src + offset, n);
    return true;
}

bool ff_vive_format_nal_append(uint64_t job, uint64_t i, uint64_t offset, uint64_t n, uint64_t *status)
{
    NALUList *list = ((FormatNAL *)(uintptr_t)job)->list;
    NALU *items = av_fast_realloc(list->nalus, &list->nalus_array_size, (i + 1) * sizeof(*items));
    if (items) {
        list->nalus = items;
        items[i] = (NALU){ .offset = offset, .size = n };
        list->nb_nalus = i + 1;
    }
    *status = items ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_format_nal_item(uint64_t job, uint64_t i, uint64_t *offset, uint64_t *n)
{
    const NALU *u = &((FormatNAL *)(uintptr_t)job)->input_list->nalus[i];
    *offset = u->offset;
    *n = u->size;
    return true;
}

bool ff_vive_format_nal_range(uint64_t *status)
{
    *status = (int64_t)AVERROR(ERANGE);
    return true;
}

const uint8_t *ff_nal_find_startcode(const uint8_t *begin, const uint8_t *end)
{
    uint64_t offset;
    if (!vive_format_nal_start(begin, end - begin, 0, &offset))
        return end;
    return begin + offset;
}

int ff_nal_parse_units(AVIOContext *out, const uint8_t *src, int len)
{
    FormatNAL f = { .out = out, .src = src };
    uint64_t size;
    return vive_format_nal_packet(src, len, (uintptr_t)&f, 1, 0, &size) ? (int)size : AVERROR_INVALIDDATA;
}

int ff_nal_units_create_list(NALUList *list, const uint8_t *src, int len)
{
    FormatNAL f = { .list = list, .src = src };
    uint64_t size;
    list->nb_nalus = 0;
    return vive_format_nal_packet(src, len, (uintptr_t)&f, 0, SIZE_MAX / sizeof(NALU), &size)
        ? (int)size : AVERROR_INVALIDDATA;
}

void ff_nal_units_write_list(const NALUList *list, AVIOContext *out, const uint8_t *src)
{
    FormatNAL f = { .out = out, .input_list = list, .src = src };
    vive_format_nal_list((uintptr_t)&f, list->nb_nalus);
}

const uint8_t *ff_nal_mp4_find_startcode(const uint8_t *begin, const uint8_t *end, int width)
{
    uint64_t offset;
    return vive_format_nal_mp4(begin, end - begin, width, &offset) ? begin + offset : NULL;
}

uint8_t *ff_nal_unit_extract_rbsp(const uint8_t *src, uint32_t len, uint32_t *dst_len, int header)
{
    size_t capacity = (size_t)len + AV_INPUT_BUFFER_PADDING_SIZE;
    uint8_t *dst = av_malloc(capacity);
    uint64_t used;
    if (dst && !vive_format_nal_rbsp(src, len, dst, capacity, (uint32_t)header,
                                     AV_INPUT_BUFFER_PADDING_SIZE, &used)) {
        av_free(dst);
        return NULL;
    }
    if (dst)
        *dst_len = used;
    return dst;
}
