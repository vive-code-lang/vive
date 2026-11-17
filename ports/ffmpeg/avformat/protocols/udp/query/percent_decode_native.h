/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_query.h>
#include <vive_query_overlap.h>

char *ff_urldecode(const char *url, int plus)
{
    uint64_t written;
    if (!url) return NULL;
    size_t size = strlen(url) + 1;
    uint8_t *out = av_malloc(size);
    if (out && !vive_url_percent_decode((const uint8_t *)url, size, NULL, 0, out, size, 0, 0, plus, 0, &written))
        av_freep(&out);
    return (char *)out;
}

int ff_urldecode_len(char *dest, size_t capacity, const char *url, size_t maximum, int plus)
{
    size_t size = FFMIN(strlen(url), maximum);
    FFViveOverlapView v = ff_vive_overlap_view((const uint8_t *)url, size, (uint8_t *)dest, capacity);
    uint64_t written;
    return vive_url_percent_decode(v.prefix, v.before, v.suffix, v.after, (uint8_t *)dest, capacity,
                                   v.middle, v.shared, plus, 1, &written) ? (int)written : AVERROR(EINVAL);
}
