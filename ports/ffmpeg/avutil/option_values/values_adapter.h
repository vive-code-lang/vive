/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_opt_values.h>
#include "libavutil/intfloat.h"

static int ff_media_read(void *obj, const char *name, int flags, enum AVOptionType kind,
                         void *first, void *second)
{
    uint64_t status;
    return vive_ff_media_get((uintptr_t)obj, (uintptr_t)name, (unsigned)flags, kind,
                             (uintptr_t)first, (uintptr_t)second, (uint32_t)AVERROR_OPTION_NOT_FOUND,
                             (uint32_t)AVERROR(EINVAL), &status) ? (int32_t)status : AVERROR(EINVAL);
}

static int ff_media_write(void *obj, const char *name, int flags, enum AVOptionType kind,
                          uint64_t first, uint64_t second, int count)
{
    uint64_t status;
    return vive_ff_media_set((uintptr_t)obj, (uintptr_t)name, (unsigned)flags, kind,
                             first, second, count, (uint32_t)AVERROR(EINVAL),
                             (uint32_t)AVERROR(ERANGE), &status) ? (int32_t)status : AVERROR(EINVAL);
}

bool ff_vive_media_prepare(uint64_t object, uint64_t name, uint64_t flags, uint64_t kind,
                           uint64_t *code, uint64_t *option, uint64_t *field)
{
    const AVOption *o = NULL;
    void *ptr = NULL;
    *code = (uint32_t)opt_set_init((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                   (int)flags, kind, NULL, &o, &ptr);
    *option = (uintptr_t)o;
    *field = (uintptr_t)ptr;
    return true;
}

bool ff_vive_media_find(uint64_t object, uint64_t name, uint64_t flags,
                        uint64_t *option, uint64_t *owner)
{
    void *target = NULL;
    *option = (uintptr_t)av_opt_find2((void *)(uintptr_t)object, (const char *)(uintptr_t)name,
                                      NULL, 0, (int)flags, &target);
    *owner = (uintptr_t)target;
    return true;
}

bool ff_vive_media_properties(uint64_t descriptor, uint64_t *kind, uint64_t *offset,
                              uint64_t *name, uint64_t *low, uint64_t *high)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    *kind = o->type;
    *offset = (uint64_t)(int64_t)o->offset;
    *name = (uintptr_t)o->name;
    *low = av_double2int(o->min);
    *high = av_double2int(o->max);
    return true;
}

bool ff_vive_media_put32(uint64_t field, uint64_t index, uint64_t value)
{
    uint32_t raw = value;
    memcpy((uint8_t *)(uintptr_t)field + index * sizeof(raw), &raw, sizeof(raw));
    return true;
}

bool ff_vive_media_copy32(uint64_t out, uint64_t field, uint64_t index)
{
    memmove((void *)(uintptr_t)out, (const uint8_t *)(uintptr_t)field + index * sizeof(int), sizeof(int));
    return true;
}

bool ff_vive_media_layout_copy(uint64_t dst, uint64_t src, uint64_t *code)
{
    *code = (uint32_t)av_channel_layout_copy((AVChannelLayout *)(uintptr_t)dst,
                                            (const AVChannelLayout *)(uintptr_t)src);
    return true;
}

static const char *ff_media_format_name(enum AVOptionType kind, unsigned spelling)
{
    static const char *const format[2][2] = {
        { "pixel", "pixel format" }, { "sample", "sample format" },
    };
    return format[kind == AV_OPT_TYPE_SAMPLE_FMT][spelling];
}

bool ff_vive_media_type_error(uint64_t object, uint64_t name, uint64_t kind)
{
    void *obj = (void *)(uintptr_t)object;
    const char *key = (const char *)(uintptr_t)name;
    if (kind == AV_OPT_TYPE_IMAGE_SIZE)
        av_log(obj, AV_LOG_ERROR, "The value for option '%s' is not a image size.\n", key);
    else if (kind == AV_OPT_TYPE_CHLAYOUT)
        av_log(obj, AV_LOG_ERROR, "The value for option '%s' is not a channel layout.\n", key);
    else
        av_log(obj, AV_LOG_ERROR, "The value for option '%s' is not a %s format.\n",
               ff_media_format_name(kind, 0), key);
    return true;
}

bool ff_vive_media_size_error(uint64_t object, uint64_t name, uint64_t width, uint64_t height)
{
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR, "Invalid negative size value %dx%d for size '%s'\n",
           (int32_t)width, (int32_t)height, (const char *)(uintptr_t)name);
    return true;
}

bool ff_vive_media_format_error(uint64_t object, uint64_t name, uint64_t kind, uint64_t spelling,
                                uint64_t value, uint64_t low, uint64_t high)
{
    av_log((void *)(uintptr_t)object, AV_LOG_ERROR,
           "Value %d for parameter '%s' out of %s format range [%d - %d]\n", (int32_t)value,
           (const char *)(uintptr_t)name, ff_media_format_name(kind, spelling), (int32_t)low, (int32_t)high);
    return true;
}
