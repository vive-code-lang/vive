/* SPDX-License-Identifier: LGPL-2.1-or-later */
struct ViveOptMapApply {
    void *obj, *target, *field;
    const AVOption *option;
    int flags;
};

bool vive_optmap_load(uint64_t slot, uint64_t *value)
{
    *value = (uintptr_t)*(AVDictionary **)(uintptr_t)slot;
    return true;
}

bool vive_optmap_store(uint64_t slot, uint64_t value)
{
    *(AVDictionary **)(uintptr_t)slot = (AVDictionary *)(uintptr_t)value;
    return true;
}

bool vive_optmap_exchange(uint64_t slot, uint64_t value, uint64_t *old)
{
    AVDictionary **p = (void *)(uintptr_t)slot;
    *old = (uintptr_t)*p;
    *p = (void *)(uintptr_t)value;
    return true;
}

bool vive_optmap_free(uint64_t value)
{
    AVDictionary *m = (void *)(uintptr_t)value;
    av_dict_free(&m);
    return true;
}

bool vive_optmap_parse(uint64_t text, uint64_t *map, uint64_t *code)
{
    AVDictionary *m = NULL;
    *code = (uint32_t)av_dict_parse_string(&m, (const char *)(uintptr_t)text, "=", ":", 0);
    *map = (uintptr_t)m;
    return true;
}

bool vive_optmap_copy(uint64_t dest, uint64_t source, uint64_t flags, uint64_t *map, uint64_t *code)
{
    AVDictionary *m = (void *)(uintptr_t)dest;
    *code = (uint32_t)av_dict_copy(&m, (const AVDictionary *)(uintptr_t)source, (int)flags);
    *map = (uintptr_t)m;
    return true;
}

bool vive_optmap_null_text(uint64_t out)
{
    *(uint8_t **)(uintptr_t)out = NULL;
    return true;
}

bool vive_optmap_stringify(uint64_t map, uint64_t out, uint64_t *status)
{
    *status = (uint32_t)av_dict_get_string((const AVDictionary *)(uintptr_t)map, (char **)(uintptr_t)out, '=', ':');
    return true;
}

bool vive_optmap_next(uint64_t map, uint64_t previous, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate((const AVDictionary *)(uintptr_t)map,
                                        (const AVDictionaryEntry *)(uintptr_t)previous);
    return true;
}

bool vive_optmap_same_field(uint64_t first, uint64_t second, uint64_t field, uint64_t *same)
{
    const AVDictionaryEntry *a = (const void *)(uintptr_t)first;
    const AVDictionaryEntry *b = (const void *)(uintptr_t)second;
    const char *x = field ? a->value : a->key;
    const char *y = field ? b->value : b->key;
    return vive_optmap_text_equal((const uint8_t *)x, strlen(x), (const uint8_t *)y, strlen(y), same);
}

bool vive_optmap_resolve(uint64_t state, uint64_t entry, uint64_t *slot, uint64_t *current, uint64_t *count, uint64_t *code)
{
    struct ViveOptMapApply *s = (void *)(uintptr_t)state;
    const AVDictionaryEntry *e = (const void *)(uintptr_t)entry;
    int ret = opt_set_init(s->obj, e->key, s->flags, 0, &s->target, &s->option, &s->field);
    *code = (uint32_t)ret;
    *slot = ret >= 0 && s->option->type == AV_OPT_TYPE_DICT ? (uintptr_t)s->field : 0;
    *current = *slot ? (uintptr_t)*(AVDictionary **)s->field : 0;
    *count = 0;
    if (ret >= 0 && s->option->type == (AV_OPT_TYPE_DICT | AV_OPT_TYPE_FLAG_ARRAY)) {
        *slot = (uintptr_t)*(AVDictionary ***)s->field;
        *count = *opt_array_pcount(s->field);
    }
    return true;
}

bool vive_optmap_array_item(uint64_t base, uint64_t index, uint64_t *slot, uint64_t *current)
{
    AVDictionary **items = (void *)(uintptr_t)base;
    *slot = (uintptr_t)&items[index];
    *current = (uintptr_t)items[index];
    return true;
}

bool vive_optmap_assign(uint64_t state, uint64_t entry, uint64_t *code)
{
    const struct ViveOptMapApply *s = (const void *)(uintptr_t)state;
    const AVDictionaryEntry *e = (const void *)(uintptr_t)entry;
    *code = (uint32_t)opt_set_resolved(s->obj, s->target, s->option, e->value, s->field);
    return true;
}

bool vive_optmap_remember(uint64_t map, uint64_t entry, uint64_t flags, uint64_t *next, uint64_t *code)
{
    AVDictionary *tmp = (void *)(uintptr_t)map;
    const AVDictionaryEntry *e = (const void *)(uintptr_t)entry;
    *code = (uint32_t)av_dict_set(&tmp, e->key, e->value, (int)flags);
    *next = (uintptr_t)tmp;
    return true;
}

bool vive_optmap_log(uint64_t state, uint64_t entry)
{
    struct ViveOptMapApply *s = (void *)(uintptr_t)state;
    const AVDictionaryEntry *e = (const void *)(uintptr_t)entry;
    av_log(s->obj, AV_LOG_ERROR, "Error setting option %s to value %s.\n", e->key, e->value);
    return true;
}
