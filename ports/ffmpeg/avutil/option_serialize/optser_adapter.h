/* SPDX-License-Identifier: LGPL-2.1-or-later */
struct ViveOptionSerialize {
    AVBPrint buffer;
    void *object;
    char **output;
    char separators[3];
};

bool vive_optser_invalid(uint64_t state)
{
    const struct ViveOptionSerialize *s = (const void *)(uintptr_t)state;
    av_log(s->object, AV_LOG_ERROR, "Invalid separator(s) found.\n");
    return true;
}

bool vive_optser_begin(uint64_t state)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    av_bprint_init(&s->buffer, 64, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}

bool vive_optser_cancel(uint64_t state)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    av_bprint_finalize(&s->buffer, NULL);
    return true;
}

bool vive_optser_complete(uint64_t state, uint64_t *yes)
{
    const struct ViveOptionSerialize *s = (const void *)(uintptr_t)state;
    *yes = av_bprint_is_complete(&s->buffer);
    return true;
}

bool vive_optser_finish(uint64_t state, uint64_t *text, uint64_t *code)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    char *result = NULL;
    *code = (uint32_t)av_bprint_finalize(&s->buffer, &result);
    *text = (uintptr_t)result;
    return true;
}

bool vive_optser_child(uint64_t object, uint64_t previous, uint64_t *next)
{
    *next = (uintptr_t)av_opt_child_next((void *)(uintptr_t)object, (void *)(uintptr_t)previous);
    return true;
}

/* Scalar and array string fields are the two AVOption storage types whose
 * real char * cell can be passed as av_opt_serialize's public output. */
static int optser_owns_output(const AVOption *option, void *object, char **output)
{
    if (option->offset <= 0 ||
        (option->type != AV_OPT_TYPE_STRING && option->type != (AV_OPT_TYPE_STRING | AV_OPT_TYPE_FLAG_ARRAY)))
        return 0;
    uint8_t *slot = (uint8_t *)object + option->offset;
    if (option->type == AV_OPT_TYPE_STRING)
        return (void *)slot == (void *)output;
    char **array = *(char ***)slot;
    uintptr_t at = (uintptr_t)output;
    if (!array || at < (uintptr_t)array)
        return 0;
    uintptr_t offset = at - (uintptr_t)array;
    return !(offset % sizeof(*array)) && offset / sizeof(*array) < *opt_array_pcount(slot);
}

bool vive_optser_next(uint64_t state, uint64_t object, uint64_t previous,
                      uint64_t *item, uint64_t *constant, uint64_t *bits, uint64_t *covers)
{
    const struct ViveOptionSerialize *s = (const void *)(uintptr_t)state;
    void *obj = (void *)(uintptr_t)object;
    const AVOption *o = av_opt_next(obj, (const void *)(uintptr_t)previous);
    *item = (uintptr_t)o;
    *constant = o && o->type == AV_OPT_TYPE_CONST;
    *bits = o ? (uint32_t)o->flags : 0;
    *covers = o && optser_owns_output(o, obj, s->output);
    return true;
}

bool vive_optser_default(uint64_t object, uint64_t item, uint64_t *result)
{
    *result = (uint32_t)av_opt_is_set_to_default((void *)(uintptr_t)object, (const void *)(uintptr_t)item);
    return true;
}

bool vive_optser_read(uint64_t object, uint64_t item, uint64_t *ptr, uint64_t *code)
{
    const AVOption *o = (const void *)(uintptr_t)item;
    uint8_t *value = NULL;
    *code = (uint32_t)av_opt_get((void *)(uintptr_t)object, o->name, 0, &value);
    *ptr = (uintptr_t)value;
    return true;
}

bool vive_optser_free(uint64_t ptr)
{
    av_free((void *)(uintptr_t)ptr);
    return true;
}

bool vive_optser_separator(uint64_t state, uint64_t which)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    av_bprint_append_data(&s->buffer, s->separators + which, 1);
    return true;
}

bool vive_optser_escape(uint64_t state, uint64_t item, uint64_t value)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    const char *text = item ? ((const AVOption *)(uintptr_t)item)->name : (const char *)(uintptr_t)value;
    av_bprint_escape(&s->buffer, text, s->separators, AV_ESCAPE_MODE_BACKSLASH, 0);
    return true;
}

bool vive_optser_publish(uint64_t state, uint64_t text, uint64_t owned)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    if (owned)
        av_freep(s->output);
    *s->output = (char *)(uintptr_t)text;
    return true;
}

bool vive_optser_fail_output(uint64_t state, uint64_t owned)
{
    struct ViveOptionSerialize *s = (void *)(uintptr_t)state;
    if (!owned)
        *s->output = NULL;
    return true;
}
