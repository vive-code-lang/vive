/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveDefault {
    void *object;
    const char *format;
    va_list args;
    AVBPrint part[5];
    char line[LINE_SZ];
} FFViveDefault;

static int vlog_prefix = 1, vlog_count;
static char vlog_previous[LINE_SZ];

bool ff_vld_prepare(uint64_t key,uint64_t level,uint64_t *parent,uint64_t *child)
{
    FFViveDefault *s = (void *)(uintptr_t)key;
    int types[2];
    log_prepare_parts(s->object,(int)level,s->format,s->args,s->part,&vlog_prefix,types);
    log_join_parts(s->line,sizeof(s->line),s->part);
    *parent = (uint32_t)types[0]; *child = (uint32_t)types[1];
    return true;
}
bool ff_vld_tty(uint64_t *value)
{
    static int state;
#if HAVE_ISATTY
    if (!state) state = isatty(2) ? 1 : -1;
#endif
    *value = (uint32_t)state; return true;
}
bool ff_vld_history(uint64_t key,uint64_t *repeated,uint64_t *before,uint64_t *count)
{
    FFViveDefault *s = (void *)(uintptr_t)key;
    *before = (uint32_t)vlog_count;
    int flags = atomic_load_explicit(&av_log_flags, memory_order_relaxed);
    if (!vive_avlog_history((const uint8_t *)s->line,strlen(s->line),(uint8_t *)vlog_previous,sizeof(vlog_previous),
                            vlog_prefix,(uint32_t)flags,*before,repeated,count)) return false;
    vlog_count = (int)*count; return true;
}
bool ff_vld_repeat(uint64_t count,uint64_t ending)
{
    fprintf(stderr,vive_repeat_format,(int)count,(int)ending); return true;
}
bool ff_vld_part(uint64_t key,uint64_t part,uint64_t level,uint64_t tint)
{
    FFViveDefault *s = (void *)(uintptr_t)key;
    log_output_part(level,tint,s->part[part].str); return true;
}
bool ff_vld_trace(void)
{
#if CONFIG_VALGRIND_BACKTRACE
    VALGRIND_PRINTF_BACKTRACE("%s","");
#endif
    return true;
}
void av_log_default_callback(void *ptr,int level,const char *fmt,va_list vl)
{
    uint64_t allowed,clean,tint;
    av_assert0(vive_avlog_filter((uint32_t)level,(uint32_t)av_log_get_level(),&allowed,&clean,&tint));
    if (!allowed) return;
    ff_mutex_lock(&mutex);
    FFViveDefault message = { .object=ptr, .format=fmt };
    va_copy(message.args, vl);
    av_assert0(vive_avlog_emit((uintptr_t)&message,clean,tint));
    va_end(message.args);
    av_bprint_finalize(&message.part[3],NULL);
    ff_mutex_unlock(&mutex);
}
