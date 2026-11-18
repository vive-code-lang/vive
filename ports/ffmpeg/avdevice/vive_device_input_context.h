/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_device.h>

bool ff_vive_devctx_clear(uint64_t slot)
{
    *(AVFormatContext **)(uintptr_t)slot = NULL;
    return true;
}

bool ff_vive_devctx_allocate(uint64_t *format)
{
    *format = (uintptr_t)avformat_alloc_context();
    return true;
}

bool ff_vive_devctx_find(uint64_t name, uint64_t *device)
{
    *device = (uintptr_t)av_find_input_format((const char *)(uintptr_t)name);
    return true;
}

bool ff_vive_devctx_inspect(uint64_t device, uint64_t *allowed, uint64_t *size)
{
    const AVInputFormat *d = (const void *)(uintptr_t)device;
    *allowed = d->priv_class && AV_IS_INPUT_DEVICE(d->priv_class->category);
    *size = ffifmt(d)->priv_data_size;
    return true;
}

bool ff_vive_devctx_bind(uint64_t ref, uint64_t device)
{
    ((AVFormatContext *)(uintptr_t)ref)->iformat = (const void *)(uintptr_t)device;
    return true;
}

bool ff_vive_devctx_private(uint64_t ref, uint64_t size, uint64_t *ok)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    s->priv_data = av_mallocz(size);
    *ok = s->priv_data != NULL;
    return true;
}

bool ff_vive_devctx_defaults(uint64_t ref)
{
    AVFormatContext *s = (void *)(uintptr_t)ref;
    *(const AVClass **)s->priv_data = s->iformat->priv_class;
    av_opt_set_defaults(s->priv_data);
    return true;
}

bool ff_vive_devctx_free(uint64_t ref)
{
    avformat_free_context((void *)(uintptr_t)ref);
    return true;
}

bool ff_vive_devctx_publish(uint64_t slot, uint64_t ref)
{
    *(AVFormatContext **)(uintptr_t)slot = (void *)(uintptr_t)ref;
    return true;
}

int ff_alloc_input_device_context(AVFormatContext **out, const AVInputFormat *device, const char *name)
{
    uint64_t status;
    return vive_device_input_context((uintptr_t)out, (uintptr_t)device, (uintptr_t)name,
                                     AVERROR(EINVAL), AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}
