/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_protocols.h>
#include "libavutil/avassert.h"

typedef struct DataOpen {
    URLContext *h;
    const char *uri;
    DataContext *data;
} DataOpen;

bool ff_vive_url_data_notice(uint64_t ref, uint64_t kind, uint64_t start, uint64_t count)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    static const char *const messages[] = {
        "No ',' delimiter in URI\n", "Invalid content-type '%.*s'\n",
        "Content-type: %.*s\n", "Ignoring option '%.*s'\n", "Invalid base64 in URI\n"
    };
    av_log(job->h, (kind == 2 || kind == 3) ? AV_LOG_VERBOSE : AV_LOG_ERROR,
           messages[kind], (int)count, job->uri + start);
    return true;
}

bool ff_vive_url_data_borrow(uint64_t ref, uint64_t start, uint64_t count)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    job->data->data = (const uint8_t *)job->uri + start;
    job->data->size = count;
    return true;
}

bool ff_vive_url_data_reserve(uint64_t ref, uint64_t capacity)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    job->data->tofree = av_malloc(capacity);
    return job->data->tofree != NULL;
}

bool ff_vive_url_data_decode(uint64_t ref, uint64_t start, uint64_t capacity, uint64_t *size)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    *size = av_base64_decode(job->data->tofree, job->uri + start, capacity);
    return true;
}

bool ff_vive_url_data_commit(uint64_t ref, uint64_t size)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    job->data->data = job->data->tofree;
    job->data->size = size;
    return true;
}

bool ff_vive_url_data_release(uint64_t ref)
{
    DataOpen *job = (DataOpen *)(uintptr_t)ref;
    av_freep(&job->data->tofree);
    return true;
}

static int data_open(URLContext *h, const char *uri, int flags)
{
    DataOpen job = { h, uri, h->priv_data };
    uint64_t status;
    return vive_url_data_open((uintptr_t)&job, (const uint8_t *)uri, strlen(uri),
                              AVERROR(EINVAL), AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

static int data_read(URLContext *h, unsigned char *buf, int size)
{
    DataContext *data = h->priv_data;
    uint64_t count;
    if (!vive_url_data_read(data->data, data->size, buf, size, data->pos, &count))
        return AVERROR_EOF;
    data->pos += count;
    return count;
}
