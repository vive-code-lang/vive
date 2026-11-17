/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_token.h"

char *av_get_token(const char **buf, const char *terms)
{
    const char *src = *buf;
    size_t size = strlen(src);
    char *result = av_realloc(NULL, size + 1);
    uint64_t cursor, length;
    if (!result)
        return NULL;
    if (!vive_ff_av_get_token((const uint8_t *)src, size, (const uint8_t *)terms,
                              strlen(terms), (uint8_t *)result, size + 1, &cursor, &length)) {
        av_free(result);
        return NULL;
    }
    *buf = src + cursor;
    char *small = av_realloc(result, length + 1);
    return small ? small : result;
}

char *av_strtok(char *text, const char *terms, char **saveptr)
{
    uint64_t a, b, c, d, start, next;
    if (!text && !(text = *saveptr))
        return NULL;
    /* A delimiter string can itself occupy part of the input. Finish reading
     * it before handing the worker the writable string. */
    vive_ff_token_delimiters((const uint8_t *)terms, strlen(terms), &a, &b, &c, &d);
    vive_ff_av_strtok((uint8_t *)text, strlen(text), a, b, c, d, &start, &next);
    *saveptr = next == UINT64_MAX ? NULL : text + next;
    return start == UINT64_MAX ? NULL : text + start;
}
