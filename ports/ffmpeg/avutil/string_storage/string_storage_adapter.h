/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_string_storage.h"
#include "vive_storage_overlap.h"

static size_t ff_vive_av_copy(char *dst, const char *src, size_t cap, size_t start, int append)
{
    size_t len = strlen(src);
    uintptr_t tail;
    FFViveOverlapView v = ff_vive_overlap_cstring((const uint8_t *)src, len, (uint8_t *)dst, cap, &tail);
    uint64_t result;
    vive_ff_av_strlcopy(v.prefix, v.before, v.suffix, v.after, (uint8_t *)dst, cap,
                        v.middle, v.shared, tail, len, start, append, &result);
    return result;
}

typedef struct FFViveStringFormat {
    char *buffer;
    const char *format;
    va_list args;
} FFViveStringFormat;

bool ff_vive_string_vsnprintf(uint64_t handle, uint64_t at, uint64_t size, uint64_t *out)
{
    FFViveStringFormat *job = (FFViveStringFormat *)(uintptr_t)handle;
    va_list copy;
    va_copy(copy, job->args);
    int n = vsnprintf(job->buffer ? job->buffer + at : NULL, size, job->format, copy);
    va_end(copy);
    *out = (uint64_t)(int64_t)n;
    return true;
}

bool ff_vive_string_allocate(uint64_t handle, uint64_t size)
{
    FFViveStringFormat *job = (FFViveStringFormat *)(uintptr_t)handle;
    job->buffer = av_malloc(size);
    return job->buffer != NULL;
}

bool ff_vive_string_release(uint64_t handle)
{
    FFViveStringFormat *job = (FFViveStringFormat *)(uintptr_t)handle;
    av_freep(&job->buffer);
    return true;
}

bool ff_vive_string_append(uint64_t handle, const uint8_t *data, size_t n)
{
    av_bprint_append_data((AVBPrint *)(uintptr_t)handle, (const char *)data, (unsigned)n);
    return true;
}

static char *ff_vive_strireplace(const char *str, const char *from, const char *to)
{
    AVBPrint output;
    char *result = NULL;
    av_bprint_init(&output, 1, AV_BPRINT_SIZE_UNLIMITED);
    vive_ff_av_replace((uintptr_t)&output, (const uint8_t *)str, strlen(str),
                       (const uint8_t *)from, strlen(from), (const uint8_t *)to, strlen(to));
    av_bprint_finalize(&output, av_bprint_is_complete(&output) ? &result : NULL);
    return result;
}

static uint64_t ff_vive_av_path_cut(const char *path, int directory)
{
    uint64_t offset;
#if HAVE_DOS_PATHS
    const int dos = 1;
#else
    const int dos = 0;
#endif
    vive_ff_av_path_part((const uint8_t *)path, path ? strlen(path) : 0, dos, directory, &offset);
    return offset;
}

static char *ff_vive_av_path_join(const char *path, const char *part)
{
    size_t p = path ? strlen(path) : 0, c = part ? strlen(part) : 0;
    uint64_t need;
    if ((!path && !part) || !vive_ff_av_path_capacity(p, c, path && part, &need) || need > SIZE_MAX)
        return NULL;
    char *result = av_malloc(need);
    if (result)
        vive_ff_av_path_join((const uint8_t *)path, p, (const uint8_t *)part, c,
                             (uint8_t *)result, need);
    return result;
}
