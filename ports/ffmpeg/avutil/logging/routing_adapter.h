/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "routing_api.h"
#include "vive_log_data.h"

typedef void (*FFViveLogCallback)(void *, int, const char *, va_list);
static atomic_uintptr_t av_log_callback = (uintptr_t)av_log_default_callback;

typedef struct FFViveLogArguments {
    void *object;
    const char *format;
    va_list args;
} FFViveLogArguments;

const char *av_default_item_name(void *obj)
{
    return (*(const AVClass *const *)obj)->class_name;
}
AVClassCategory av_default_get_category(void *obj)
{
    return (*(const AVClass *const *)obj)->category;
}

bool ff_vlr_offset(uint64_t cls, uint64_t *offset)
{
    *offset = (uint32_t)((const AVClass *)(uintptr_t)cls)->log_level_offset_offset;
    return true;
}
bool ff_vlr_read(uint64_t base, uint64_t offset, uint64_t *value)
{
    const uint8_t *p = (const uint8_t *)(uintptr_t)base + (int32_t)offset;
    *value = (uint32_t)*(const int *)p;
    return true;
}
bool ff_vlr_store(uint64_t address, uint64_t value)
{
    *(int *)(uintptr_t)address = (int32_t)value;
    return true;
}
bool ff_vlr_callback(uint64_t *address)
{
    *address = atomic_load_explicit(&av_log_callback, memory_order_relaxed);
    return true;
}
bool ff_vlr_forward(uint64_t key, uint64_t level)
{
    FFViveLogArguments *s = (void *)(uintptr_t)key;
    av_vlog(s->object, (int32_t)level, s->format, s->args);
    return true;
}
bool ff_vlr_notice(uint64_t key, uint64_t level, uint64_t which)
{
    const FFViveLogArguments *s = (const void *)(uintptr_t)key;
    if (which)
        av_log(s->object, (int32_t)level, vive_sample_message);
    else
        av_log(s->object, (int32_t)level, vive_feature_message);
    return true;
}

void av_vlog(void *object, int level, const char *format, va_list args)
{
    uint64_t callback, effective;
    if (vive_avlog_route((uintptr_t)object, (uint32_t)level, &callback, &effective))
        ((FFViveLogCallback)(uintptr_t)callback)(object, (int32_t)effective, format, args);
}

void av_log(void *object, int level, const char *format, ...)
{
    va_list args;
    va_start(args, format);
    av_vlog(object, level, format, args);
    va_end(args);
}
void av_log_once(void *object, int initial, int subsequent, int *state, const char *format, ...)
{
    FFViveLogArguments s = { .object = object, .format = format };
    va_start(s.args, format);
    av_assert0(vive_avlog_once((uintptr_t)&s, (uintptr_t)state, (uint32_t)initial, (uint32_t)subsequent));
    va_end(s.args);
}
void avpriv_request_sample(void *object, const char *format, ...)
{
    FFViveLogArguments s = { .object = object, .format = format };
    va_start(s.args, format);
    av_assert0(vive_avlog_request((uintptr_t)&s, 1));
    va_end(s.args);
}
void avpriv_report_missing_feature(void *object, const char *format, ...)
{
    FFViveLogArguments s = { .object = object, .format = format };
    va_start(s.args, format);
    av_assert0(vive_avlog_request((uintptr_t)&s, 0));
    va_end(s.args);
}

int av_log_get_level(void) { return atomic_load_explicit(&av_log_level, memory_order_relaxed); }
void av_log_set_level(int level) { atomic_store_explicit(&av_log_level, level, memory_order_relaxed); }
int av_log_get_flags(void) { return atomic_load_explicit(&av_log_flags, memory_order_relaxed); }
void av_log_set_flags(int flags) { atomic_store_explicit(&av_log_flags, flags, memory_order_relaxed); }
void av_log_set_callback(FFViveLogCallback callback)
{
    atomic_store_explicit(&av_log_callback, (uintptr_t)callback, memory_order_relaxed);
}
