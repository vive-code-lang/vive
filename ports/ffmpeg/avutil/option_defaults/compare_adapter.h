/* SPDX-License-Identifier: LGPL-2.1-or-later */
union FFViveDefaultScratch {
    AVChannelLayout layout;
    struct { uint8_t *data; int size; } binary;
};
#if defined(CONFIG_LIBVIVE_DICT_OPTIONS) && CONFIG_LIBVIVE_DICT_OPTIONS
enum { FF_VIVE_HAS_DICT_DEFAULT = 1 };
#else
enum { FF_VIVE_HAS_DICT_DEFAULT = 0 };
#endif

bool ff_vive_compare_descriptor(uint64_t descriptor, uint64_t *kind, uint64_t *offset)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    *kind = o->type;
    *offset = (uint64_t)(int64_t)o->offset;
    return true;
}
bool ff_vive_compare_integer(uint64_t descriptor, uint64_t address, uint64_t *value)
{
    int64_t x;
    read_number((const AVOption *)(uintptr_t)descriptor, (const void *)(uintptr_t)address, NULL, NULL, &x);
    *value = (uint64_t)x;
    return true;
}
bool ff_vive_compare_pointer(uint64_t address, uint64_t *value)
{
    *value = (uintptr_t)*(char **)(uintptr_t)address;
    return true;
}
bool ff_vive_compare_word32(uint64_t address, uint64_t *value)
{
    uint32_t raw;
    memcpy(&raw, (const void *)(uintptr_t)address, sizeof(raw));
    *value = raw;
    return true;
}
bool ff_vive_compare_word64(uint64_t address, uint64_t *value)
{
    memcpy(value, (const void *)(uintptr_t)address, sizeof(*value));
    return true;
}
bool ff_vive_compare_pair(uint64_t address, uint64_t *a, uint64_t *b)
{
    int pair[2];
    memcpy(pair, (const void *)(uintptr_t)address, sizeof(pair));
    *a = (uint64_t)(int64_t)pair[0];
    *b = (uint64_t)(int64_t)pair[1];
    return true;
}
bool ff_vive_compare_blob(uint64_t address, uint64_t *ptr, uint64_t *size)
{
    const uint8_t *const *p = (const uint8_t *const *)(uintptr_t)address;
    *ptr = (uintptr_t)*p;
    *size = (uint64_t)(int64_t)*(const int *)(p + 1);
    return true;
}
bool ff_vive_compare_length(uint64_t text, uint64_t *length)
{
    *length = strlen((const char *)(uintptr_t)text);
    return true;
}
bool ff_vive_compare_string(uint64_t left, uint64_t right, uint64_t *equal)
{
    const char *a = (const char *)(uintptr_t)left, *b = (const char *)(uintptr_t)right;
    return vive_ff_opt_value_bytes((const uint8_t *)a, strlen(a), (const uint8_t *)b, strlen(b), equal);
}
bool ff_vive_compare_none(uint64_t text, uint64_t *equal)
{
    return ff_vive_compare_string(text, (uintptr_t)"none", equal);
}
bool ff_vive_compare_decode_binary(uint64_t text, uint64_t scratch, uint64_t *status)
{
    union FFViveDefaultScratch *s = (void *)(uintptr_t)scratch;
    *status = (uint64_t)(int64_t)set_string_binary(NULL, NULL, (const char *)(uintptr_t)text, &s->binary.data);
    return true;
}
bool ff_vive_compare_memory(uint64_t left, uint64_t right, uint64_t length, uint64_t *equal)
{
    return vive_ff_opt_value_bytes((const uint8_t *)(uintptr_t)left, (size_t)length,
                                   (const uint8_t *)(uintptr_t)right, (size_t)length, equal);
}
bool ff_vive_compare_free(uint64_t pointer)
{
    av_free((void *)(uintptr_t)pointer);
    return true;
}
bool ff_vive_compare_array(uint64_t descriptor, uint64_t address, uint64_t *status, uint64_t *text)
{
    uint8_t *out = NULL;
    *status = (uint64_t)(int64_t)opt_get_array((const AVOption *)(uintptr_t)descriptor, (void *)(uintptr_t)address, &out);
    *text = (uintptr_t)out;
    return true;
}
bool ff_vive_compare_map(uint64_t address, uint64_t text, uint64_t *status)
{
#if defined(CONFIG_LIBVIVE_DICT_OPTIONS) && CONFIG_LIBVIVE_DICT_OPTIONS
    return vive_optmap_is_default((uintptr_t)*(AVDictionary **)(uintptr_t)address, text, status);
#else
    return false;
#endif
}
bool ff_vive_compare_channel_parse(uint64_t text, uint64_t scratch, uint64_t *status)
{
    *status = (uint64_t)(int64_t)av_channel_layout_from_string((AVChannelLayout *)(uintptr_t)scratch,
                                                              (const char *)(uintptr_t)text);
    return true;
}
bool ff_vive_compare_channel_equal(uint64_t field, uint64_t scratch, uint64_t *yes)
{
    *yes = !av_channel_layout_compare((const AVChannelLayout *)(uintptr_t)field,
                                      (const AVChannelLayout *)(uintptr_t)scratch);
    return true;
}
bool ff_vive_compare_channel_drop(uint64_t scratch)
{
    av_channel_layout_uninit((AVChannelLayout *)(uintptr_t)scratch);
    return true;
}
bool ff_vive_compare_size(uint64_t text, uint64_t *status, uint64_t *a, uint64_t *b)
{
    int w = 0, h = 0;
    *status = (uint64_t)(int64_t)av_parse_video_size(&w, &h, (const char *)(uintptr_t)text);
    *a = (uint64_t)(int64_t)w;
    *b = (uint64_t)(int64_t)h;
    return true;
}
bool ff_vive_compare_rate(uint64_t text, uint64_t *status, uint64_t *a, uint64_t *b)
{
    AVRational q = {0};
    *status = (uint64_t)(int64_t)av_parse_video_rate(&q, (const char *)(uintptr_t)text);
    *a = (uint64_t)(int64_t)q.num;
    *b = (uint64_t)(int64_t)q.den;
    return true;
}
bool ff_vive_compare_color(uint64_t text, uint64_t *status, uint64_t *color)
{
    uint32_t rgba = 0;
    *status = (uint64_t)(int64_t)av_parse_color((uint8_t *)&rgba, (const char *)(uintptr_t)text, -1, NULL);
    *color = rgba;
    return true;
}
bool ff_vive_compare_unknown(uint64_t obj, uint64_t descriptor)
{
    const AVOption *o = (const AVOption *)(uintptr_t)descriptor;
    av_log((void *)(uintptr_t)obj, AV_LOG_WARNING, "Not supported option type: %d, option name: %s\n", o->type, o->name);
    return true;
}
