/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "optstr_storage.h"
#include "vive_optset.h"

typedef struct OptstrBlock {
    struct OptstrBlock *next;
    uint8_t bytes[];
} OptstrBlock;

typedef struct OptstrName {
    struct OptstrName *next;
    size_t index;
    char bytes[];
} OptstrName;

typedef union OptstrLocal {
    void *align;
    uint8_t bytes[256];
} OptstrLocal;

struct ViveOptionString {
    const char *text, *keys, *pairs;
    const char *const *shorthand;
    size_t lengths[3], text_base, name_base, name_limit;
    uintptr_t names_low, names_high;
    bool private_table;
    OptstrName *saved_names;
    OptstrLocal *local;
    size_t local_used;
    OptstrBlock *blocks;
    void *object;
    const AVOption *setting;
    void *field;
    const char **cursor;
    char **key, **value;
};

static const char *optstr_name_at(const struct ViveOptionString *s, size_t index)
{
    if (!s->shorthand || index >= s->name_limit)
        return NULL;
    for (const OptstrName *n = s->saved_names; n; n = n->next)
        if (n->index == index)
            return n->bytes;
    return s->shorthand[index - s->name_base];
}

bool vive_optstr_key_alloc(uint64_t state, uint64_t begin, uint64_t end, uint64_t *raw)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    size_t length = end - begin;
    char *key = av_malloc(length + 1);
    if (!key)
        return false;
    memcpy(key, s->text + begin, length);
    key[length] = 0;
    *raw = (uintptr_t)key;
    return true;
}

bool vive_optstr_token(uint64_t state, uint64_t at, uint64_t kind, uint64_t *raw, uint64_t *next, uint64_t *nonempty)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    const char *cursor = s->text + at;
    char *string = av_get_token(&cursor, kind ? s->pairs : s->keys);
    if (!string)
        return false;
    *raw = (uintptr_t)string;
    *next = cursor - s->text;
    *nonempty = !!*string;
    return true;
}

bool vive_optstr_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool vive_optstr_publish(uint64_t state, uint64_t next, uint64_t key, uint64_t value)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    *s->cursor = s->text + next;
    *s->key = (char *)(uintptr_t)key;
    *s->value = (char *)(uintptr_t)value;
    return true;
}

bool vive_optstr_shorthand(uint64_t state, uint64_t index, uint64_t *key)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    *key = (uintptr_t)optstr_name_at(s, index);
    return true;
}

bool vive_optstr_read_fresh(uint64_t state, uint64_t pos, uint64_t flags, uint64_t legacy,
                            uint64_t *key, uint64_t *value, uint64_t *after, uint64_t *code)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    bool ok = vive_option_read_at(state, (const uint8_t *)s->text, s->lengths[0],
                                  (const uint8_t *)s->keys, s->lengths[1],
                                  pos - s->text_base, flags, legacy, key, value, after, code);
    if (ok)
        *after += s->text_base;
    return ok;
}

bool vive_optstr_assign(uint64_t state, uint64_t key, uint64_t value, uint64_t search,
                        uint64_t after, uint64_t first, uint64_t enabled, uint64_t *status)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    void *target;
    s->setting = NULL;
    int ret = opt_set_init(s->object, (const char *)(uintptr_t)key, search, 0,
                           &target, &s->setting, &s->field);
    if (ret < 0) {
        *status = (uint32_t)ret;
        return true;
    }

    size_t total = s->text_base + s->lengths[0];
    if (after < total && after + 1 < total) {
        size_t next = after + 1;
        s->text += next - s->text_base;
        s->text_base = next;
        s->lengths[0] = total - next;
        if (!vive_option_preserve(state, first, enabled, status))
            return false;
        if (*status)
            return true;
    }
    *status = (uint32_t)opt_set_resolved(s->object, target, s->setting,
                                         (const char *)(uintptr_t)value, s->field);
    return true;
}

bool vive_optstr_report(uint64_t state, uint64_t event, uint64_t at, uint64_t key, uint64_t value, uint64_t code)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    const char *k = (const void *)(uintptr_t)key, *v = (const void *)(uintptr_t)value;
    switch (event) {
    case 0:
        av_log(s->object, AV_LOG_ERROR, "Missing key or no key/value separator found after key '%s'\n", k);
        break;
    case 1:
        if ((int32_t)code == AVERROR(EINVAL))
            av_log(s->object, AV_LOG_ERROR, "No option name near '%s'\n", s->text + (at - s->text_base));
        else
            av_log(s->object, AV_LOG_ERROR, "Unable to parse '%s': %s\n", s->text + (at - s->text_base), av_err2str((int32_t)code));
        break;
    case 2: av_log(s->object, AV_LOG_DEBUG, "Setting '%s' to value '%s'\n", k, v); break;
    case 3: av_log(s->object, AV_LOG_DEBUG, "Setting entry with key '%s' to value '%s'\n", k, v); break;
    case 4: av_log(s->object, AV_LOG_ERROR, "Option '%s' not found\n", s->setting ? s->setting->name : k); break;
    case 5: av_log(s->object, AV_LOG_ERROR, "Key '%s' not found.\n", s->setting ? s->setting->name : k); break;
    }
    return true;
}

static const char *optstr_part(const struct ViveOptionString *s, unsigned kind, size_t index)
{
    switch (kind) {
    case 0: return s->text;
    case 1: return s->keys;
    case 2: return s->pairs;
    default: return optstr_name_at(s, index);
    }
}

bool vive_optstr_live_string(uint64_t state, uint64_t kind, uint64_t index,
                             uint64_t *length, uint64_t *live)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    const char *p = optstr_part(s, kind, index);
    *length = kind < 3 ? s->lengths[kind] : strlen(p);
    *live = optstr_storage_overlaps(s->setting, s->field, p, *length + 1);
    return true;
}

static void *optstr_hold(struct ViveOptionString *s, size_t n, size_t alignment)
{
    size_t at = FFALIGN(s->local_used, alignment);
    if (at <= sizeof(s->local->bytes) && n <= sizeof(s->local->bytes) - at) {
        s->local_used = at + n;
        return s->local->bytes + at;
    }
    if (n > SIZE_MAX - sizeof(OptstrBlock))
        return NULL;
    OptstrBlock *b = av_malloc(sizeof(*b) + n);
    if (!b)
        return NULL;
    b->next = s->blocks;
    s->blocks = b;
    return b->bytes;
}

bool vive_optstr_pop_block(uint64_t state, uint64_t *raw)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    OptstrBlock *b = s->blocks;
    if (b)
        s->blocks = b->next;
    *raw = (uintptr_t)b;
    return true;
}

bool vive_optstr_save_string(uint64_t state, uint64_t kind, uint64_t index, uint64_t length)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    const char *p = optstr_part(s, kind, index);
    unsigned char *dst;
    if (kind == 3 && !s->private_table) {
        if (length >= SIZE_MAX - sizeof(OptstrName))
            return false;
        OptstrName *n = optstr_hold(s, sizeof(*n) + length + 1, _Alignof(OptstrName));
        if (!n)
            return false;
        n->index = index;
        n->next = s->saved_names;
        s->saved_names = n;
        dst = (uint8_t *)n->bytes;
    } else {
        dst = optstr_hold(s, length + 1, 1);
        if (!dst)
            return false;
        switch (kind) {
        case 0: s->text = (char *)dst; break;
        case 1: s->keys = (char *)dst; break;
        case 2: s->pairs = (char *)dst; break;
        default: ((const char **)s->shorthand)[index - s->name_base] = (char *)dst; break;
        }
    }
    return vive_option_copy_text((const uint8_t *)p, length, dst, length + 1);
}

bool vive_optstr_names(uint64_t state, uint64_t first, uint64_t *count,
                       uint64_t *table_live, uint64_t *names_live)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    *count = *table_live = *names_live = 0;
    if (!s->shorthand)
        return true;
    if (s->name_limit == SIZE_MAX) {
        uint64_t upper, i = 0;
        if (!vive_option_shorthand_limit((const uint8_t *)s->text, s->lengths[0],
                                         (const uint8_t *)s->pairs, s->lengths[2],
                                         SIZE_MAX - first, &upper))
            return false;
        s->names_low = UINTPTR_MAX;
        while (i < upper && s->shorthand[first + i]) {
            const char *p = s->shorthand[first + i++];
            uintptr_t start = (uintptr_t)p;
            s->names_low = FFMIN(s->names_low, start);
            s->names_high = FFMAX(s->names_high, start + strlen(p));
        }
        s->name_limit = first + i;
    }
    *count = s->name_limit - first;
    if (!*count)
        return true;
    *table_live = !s->private_table &&
        optstr_storage_overlaps(s->setting, s->field, s->shorthand + (first - s->name_base),
                                *count * sizeof(*s->shorthand));
    *names_live = optstr_storage_overlaps(s->setting, s->field, (const void *)s->names_low,
                                          s->names_high - s->names_low + 1);
    return true;
}

bool vive_optstr_save_table(uint64_t state, uint64_t first, uint64_t count)
{
    struct ViveOptionString *s = (void *)(uintptr_t)state;
    if (count >= SIZE_MAX / sizeof(char *))
        return false;
    const char **names = optstr_hold(s, (count + 1) * sizeof(*names), _Alignof(char *));
    if (!names)
        return false;
    for (size_t i = 0; i < count; i++)
        names[i] = optstr_name_at(s, first + i);
    names[count] = NULL;
    s->shorthand = names;
    s->name_base = first;
    s->saved_names = NULL;
    s->private_table = true;
    return true;
}

bool vive_optstr_apply_input(uint64_t state, uint64_t legacy, uint64_t missing, uint64_t *status)
{
    const struct ViveOptionString *s = (void *)(uintptr_t)state;
    return vive_option_set_text(state, s->lengths[0], legacy, missing, status);
}

static int optstr_get(const char **cursor, const char *keys, const char *pairs,
                      unsigned flags, char **key, char **value)
{
    struct ViveOptionString s = {.text = *cursor, .keys = keys, .pairs = pairs,
                                 .cursor = cursor, .key = key, .value = value};
    uint64_t status;
    av_assert0(vive_option_key_value((uintptr_t)&s, (const uint8_t *)s.text, strlen(s.text),
                                     (const uint8_t *)keys, strlen(keys), flags,
                                     (uintptr_t)key, (uintptr_t)value, &status));
    return (int32_t)status;
}

static int optstr_set(void *obj, const char *text, const char *const *shorthand,
                      const char *keys, const char *pairs, int legacy)
{
    if (!text || !*text)
        return 0;
    OptstrLocal local;
    struct ViveOptionString s = {.text = text, .keys = keys, .pairs = pairs, .shorthand = shorthand,
                                 .object = obj, .local = &local, .name_limit = SIZE_MAX,
                                 .lengths = {strlen(text), strlen(keys), strlen(pairs)}};
    uint64_t status;
    av_assert0(vive_option_set_input((uintptr_t)&s, legacy, (uint32_t)AVERROR_OPTION_NOT_FOUND, &status));
    return (int32_t)status;
}
