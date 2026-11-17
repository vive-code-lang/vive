/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_logging.h"
#include "vive_log_data.h"

typedef struct FFViveLogParts {
    void *object;
    const AVClass *class;
    const char *fmt;
    va_list args;
    AVBPrint *parts;
    int *prefix;
    struct tm local;
} FFViveLogParts;

static FFViveLogParts *vlog_parts(uint64_t key) { return (void *)(uintptr_t)key; }
bool ff_vfp_init(uint64_t key,uint64_t n,uint64_t limit)
{
    av_bprint_init(&vlog_parts(key)->parts[n], 0, limit); return true;
}
bool ff_vfp_flags(uint64_t *flags)
{
    *flags = (uint32_t)atomic_load_explicit(&av_log_flags, memory_order_relaxed); return true;
}
bool ff_vfp_prefix_get(uint64_t key,uint64_t *value) { *value = !!*vlog_parts(key)->prefix; return true; }
bool ff_vfp_prefix_set(uint64_t key,uint64_t value) { *vlog_parts(key)->prefix = value; return true; }
bool ff_vfp_parent(uint64_t key, uint64_t *obj)
{
    const FFViveLogParts *s = vlog_parts(key);
    int at = s->class->parent_log_context_offset;
    *obj = at ? (uintptr_t)*(void **)((uint8_t *)s->object + at) : 0; return true;
}
bool ff_vfp_class(uint64_t obj, uint64_t *cls)
{
    *cls = (uintptr_t)*(const AVClass *const *)(uintptr_t)obj; return true;
}
bool ff_vfp_version(uint64_t cls,uint64_t *version)
{
    *version = (uint32_t)((const AVClass *)(uintptr_t)cls)->version; return true;
}
bool ff_vfp_kind(uint64_t cls, uint64_t *kind)
{
    *kind = (uint32_t)((const AVClass *)(uintptr_t)cls)->category; return true;
}
bool ff_vfp_callback(uint64_t cls,uint64_t obj,uint64_t default_kind,uint64_t *kind)
{
    const AVClass *c = (const void *)(uintptr_t)cls;
    *kind = c->get_category ? c->get_category((void *)(uintptr_t)obj) : default_kind;
    return true;
}
bool ff_vfp_caption(uint64_t key,uint64_t n,uint64_t addr,uint64_t cls)
{
    const AVClass *c = (const void *)(uintptr_t)cls;
    void *obj = (void *)(uintptr_t)addr;
    const char *name = (c->item_name ? c->item_name : av_default_item_name)(obj);
    av_bprintf(&vlog_parts(key)->parts[n], "[%s @ %p] ", name, obj); return true;
}
bool ff_vfp_clock(uint64_t *us) { *us = (uint64_t)av_gettime(); return true; }
bool ff_vfp_calendar(uint64_t key,uint64_t seconds,uint64_t *present)
{
    time_t time = (time_t)seconds;
    *present = localtime_r(&time, &vlog_parts(key)->local) != NULL; return true;
}
bool ff_vfp_time(uint64_t key,uint64_t field,uint64_t millis)
{
    FFViveLogParts *s = vlog_parts(key);
    if (field < 2) av_bprint_strftime(&s->parts[4], field == 0 ? "%Y-%m-%d " : "%H:%M:%S", &s->local);
    else av_bprintf(&s->parts[4], ".%03d ", (int)millis);
    return true;
}
bool ff_vfp_level(uint64_t key,uint64_t index)
{
    av_bprintf(&vlog_parts(key)->parts[2], "[%s] ", vive_level_names[index]); return true;
}
bool ff_vfp_message(uint64_t key)
{
    FFViveLogParts *s = vlog_parts(key);
    av_vbprintf(&s->parts[3], s->fmt, s->args); return true;
}
bool ff_vfp_status(uint64_t key,uint64_t n,uint64_t *visible,uint64_t *last)
{
    const AVBPrint *p = &vlog_parts(key)->parts[n];
    *visible = !!p->str[0];
    *last = p->len && p->len <= p->size ? (uint8_t)p->str[p->len - 1] : 0;
    return true;
}

static void log_prepare_parts(void *obj, int level, const char *fmt, va_list vl,
                              AVBPrint part[5], int *prefix, int type[2])
{
    const AVClass *c = obj ? *(const AVClass **)obj : NULL;
    FFViveLogParts s = { .object=obj, .class=c, .fmt=fmt, .parts=part, .prefix=prefix };
    uint64_t a,b;
    va_copy(s.args, vl);
    av_assert0(vive_avlog_parts((uintptr_t)&s,(uintptr_t)obj,(uintptr_t)c,(uint32_t)level,
                               type != NULL,AV_CLASS_CATEGORY_NB,AV_BPRINT_SIZE_AUTOMATIC,&a,&b));
    va_end(s.args);
    if (type) { type[0] = a; type[1] = b; }
}
static int log_join_parts(char *dst,size_t size,AVBPrint part[5])
{
    uint64_t length;
#define VLOG_TEXT(i) (const uint8_t *)part[i].str, strlen(part[i].str)
    av_assert0(vive_avlog_join(VLOG_TEXT(0),VLOG_TEXT(1),VLOG_TEXT(2),VLOG_TEXT(3),
                              (uint8_t *)dst, size, &length));
#undef VLOG_TEXT
    return (int)length;
}
int av_log_format_line2(void *obj,int level,const char *fmt,va_list vl,char *line,int size,int *prefix)
{
    AVBPrint part[5];
    log_prepare_parts(obj,level,fmt,vl,part,prefix,NULL);
    int ret = log_join_parts(line,(size_t)size,part);
    av_bprint_finalize(&part[3],NULL);
    return ret;
}
void av_log_format_line(void *obj,int level,const char *fmt,va_list vl,char *line,int size,int *prefix)
{
    av_log_format_line2(obj,level,fmt,vl,line,size,prefix);
}
