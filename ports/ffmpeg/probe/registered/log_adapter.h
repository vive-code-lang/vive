/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_log_lock(void) { ff_mutex_lock(&log_mutex); return true; }
bool ff_vive_log_unlock(void) { ff_mutex_unlock(&log_mutex); return true; }
bool ff_vive_log_count(uint64_t *n) { *n=log_buffer_size; return true; }
bool ff_vive_log_reset(void) { log_buffer_size=0; return true; }

bool ff_vive_log_reserve(uint64_t *row)
{
    LogBuffer *grown=av_realloc_array(log_buffer,(size_t)log_buffer_size+1,sizeof(*grown));
    if (grown) {
        log_buffer=grown;
        *row=(uintptr_t)&log_buffer[log_buffer_size];
    } else *row=0;
    return true;
}
bool ff_vive_log_describe(uint64_t context, uint64_t *name, uint64_t *category, uint64_t *parent)
{
    void *ptr=(void *)(uintptr_t)context;
    AVClass *cls=ptr ? *(AVClass **)ptr : NULL;
    *name=*category=*parent=0;
    if (cls) {
        *name=(uintptr_t)cls->item_name(ptr);
        *category=(int64_t)(cls->get_category ? cls->get_category(ptr) : cls->category);
        if (cls->parent_log_context_offset)
            *parent=(uintptr_t)*(void **)((uint8_t *)ptr+cls->parent_log_context_offset);
    }
    return true;
}
bool ff_vive_log_retain(uint64_t row, uint64_t level, uint64_t name, uint64_t category, uint64_t parent,
                        uint64_t parent_category, const uint8_t *line, size_t capacity, uint64_t length)
{
    LogBuffer *log=(LogBuffer *)(uintptr_t)row;
    *log=(LogBuffer){.context_name=name ? av_strdup((const char *)(uintptr_t)name) : NULL,
                     .log_level=(int64_t)level, .category=category,
                     .parent_name=parent ? av_strdup((const char *)(uintptr_t)parent) : NULL,
                     .parent_category=parent_category, .log_message=av_strndup((const char *)line,length)};
    log_buffer_size++;
    return true;
}
bool ff_vive_log_values(uint64_t i, uint64_t *level, uint64_t *name, uint64_t *category, uint64_t *parent,
                        uint64_t *parent_cat, uint64_t *message)
{
    const LogBuffer *b=&log_buffer[i];
    *level=(int64_t)b->log_level; *name=(uintptr_t)b->context_name; *category=b->category;
    *parent=(uintptr_t)b->parent_name; *parent_cat=b->parent_category; *message=(uintptr_t)b->log_message;
    return true;
}
bool ff_vive_log_release(uint64_t i)
{
    av_freep(&log_buffer[i].context_name); av_freep(&log_buffer[i].parent_name); av_freep(&log_buffer[i].log_message);
    return true;
}
