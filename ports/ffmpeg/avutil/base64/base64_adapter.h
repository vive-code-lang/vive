/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "vive_av_base64.h"
#include "vive_base64_alphabet.h"
#include "vive_base64_overlap.h"

char *av_base64_encode(char *out, int capacity, const uint8_t *src, int size)
{
    uint64_t need;
    if (!vive_av_b64_encoded_size((unsigned)size, FFMAX(capacity, 0), &need))
        return NULL;
    FFViveOverlapView v = ff_vive_overlap_view(src, size, (uint8_t *)out, need);
    return vive_av_b64_encode(v.prefix, v.before, v.suffix, v.after,
                              (uint8_t *)out, need, alphabet, sizeof(alphabet),
                              v.middle, v.shared) ? out : NULL;
}

int av_base64_decode(uint8_t *out, const char *input, int capacity)
{
    const uint8_t *src = (const uint8_t *)input;
    size_t room = out ? FFMAX(capacity, 0) : 0;
    uintptr_t tail;
    FFViveOverlapView v = ff_vive_overlap_cstring(src, strlen(input), out, room, &tail);
    uint64_t written;

    return vive_av_b64_decode(v.prefix, v.before, v.suffix, v.after, out, room,
                              decode_table, sizeof(decode_table), v.middle, v.shared,
                              tail, &written) ? (int)written : AVERROR_INVALIDDATA;
}
