/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "info.h"
#include "../media.h"
#include <stdlib.h>
#include <string.h>

extern bool vive_wav_info_next(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
extern bool vive_wav_info_encode(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_wav_info_header(uint8_t *,size_t,uint64_t,uint64_t *);

/* Capture physical input chunks until the muxer asks for the first header.
   An eight-byte length keeps each payload's own parse boundary. */
bool wave_tags_collect(struct WaveTags *tags, const uint8_t *src, size_t size, uint64_t begin, uint64_t end)
{
    if (end > size || begin > end) return false;
    size_t n = (size_t)(end - begin);
    if (tags->size > SIZE_MAX - 8 || n > SIZE_MAX - tags->size - 8) return false;
    size_t total = tags->size + 8 + n;
    if (total > tags->capacity) {
        size_t cap = tags->capacity <= SIZE_MAX / 2 ? tags->capacity * 2 : total;
        if (cap < total) cap = total;
        uint8_t *data = realloc(tags->wire, cap);
        if (!data) return false;
        tags->wire = data;
        tags->capacity = cap;
    }
    uint8_t *p = tags->wire + tags->size;
    for (unsigned i = 0; i < 8; i++) p[i] = (uint8_t)((uint64_t)n >> (8 * i));
    memcpy(p + 8, src + begin, n);
    tags->size = total;
    return true;
}

bool wave_tags_file(struct WaveTags *tags, const uint8_t *src, size_t size, uint64_t data_at, uint64_t bytes)
{
    uint64_t pos=12,start,end;
    for (;;) {
        if (!vive_wav_info_next(src,size,pos,data_at,bytes,&start,&end,&pos)) return false;
        if (!start) return true;
        if (!wave_tags_collect(tags,src,size,start,end)) return false;
    }
}

/* The output is bounded by the captured bytes, up to two bytes of terminator
   and padding per written tag, the LIST header and the muxer identification. */
static bool prepare(struct WaveTags *tags, FILE *out, size_t prefix)
{
    if (tags->encoded) return true;
    if (tags->size || !tags->bitexact) {
        if (tags->size > SIZE_MAX - 128) return false;
        size_t capacity = tags->size + 128;
        uint8_t *list = malloc(capacity);
        uint64_t n;
        if (!list) return false;
        if (!vive_wav_info_encode(tags->wire, tags->size, list, capacity, tags->bitexact, out == stdout || ftell(out) < 0, prefix, &n)) {
            free(list);
            return false;
        }
        free(tags->wire);
        tags->wire = list;
        tags->size = n;
    }
    tags->encoded = true;
    return true;
}

bool wave_tags_write(FILE *out, uint8_t *header, size_t header_size, struct WaveTags *tags)
{
    if (!tags) return write_bytes(out, header, header_size);
    if (!prepare(tags, out, header_size - 8)) return false;
    if (!tags->size) return write_bytes(out, header, header_size);
    uint64_t written;
    return vive_wav_info_header(header, header_size, tags->size, &written) &&
           write_bytes(out, header, header_size - 8) && write_bytes(out, tags->wire, tags->size) &&
           write_bytes(out, header + header_size - 8, 8);
}

void wave_tags_free(struct WaveTags *tags)
{
    free(tags->wire);
}
