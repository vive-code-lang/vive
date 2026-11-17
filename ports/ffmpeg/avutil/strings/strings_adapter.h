/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_avstrings.h"

static int ff_vive_string_start(const char *s, const char *pattern, const char **rest, int fold)
{
    size_t n = strlen(pattern);
    uint64_t yes;
    vive_ff_av_prefix((const uint8_t *)s, av_strnlen(s, n), (const uint8_t *)pattern, n, fold, &yes);
    if (yes && rest)
        *rest = s + n;
    return yes;
}

static char *ff_vive_string_search(const char *s, size_t n, const char *pattern, int fold)
{
    uint64_t at;
    vive_ff_av_search((const uint8_t *)s, n, (const uint8_t *)pattern, strlen(pattern), fold, &at);
    return at == UINT64_MAX ? NULL : (char *)s + at;
}

static int ff_vive_string_compare(const char *a, const char *b, size_t n)
{
    uint64_t delta;
    vive_ff_av_compare((const uint8_t *)a, av_strnlen(a, n),
                       (const uint8_t *)b, av_strnlen(b, n), n, &delta);
    return (int)delta;
}

static int ff_vive_string_name(const char *name, const char *names)
{
    uint64_t yes;
    if (!name || !names)
        return 0;
    vive_ff_av_match_name((const uint8_t *)name, strlen(name),
                          (const uint8_t *)names, strlen(names), &yes);
    return yes;
}

static int ff_vive_string_list(const char *name, const char *list, char separator)
{
    uint64_t yes;
    vive_ff_av_match_list((const uint8_t *)name, name ? strlen(name) : 0,
                          (const uint8_t *)list, list ? strlen(list) : 0,
                          (uint8_t)separator, &yes);
    return yes;
}

static int ff_vive_string_utf8(int32_t *codep, const uint8_t **bufp, const uint8_t *end, unsigned flags)
{
    uint64_t width, code, assigned, valid;
    const uint8_t *p = *bufp;
    size_t n = p < end ? end - p : 0;
    vive_ff_utf8_scalar(p, n, 0, flags, &width, &code, &assigned, &valid);
    if (width)
        *bufp = p + width;
    if (assigned)
        *codep = (int32_t)code;
    return valid ? 0 : AVERROR(EILSEQ);
}
