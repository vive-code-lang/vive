/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_opt_render.h>

static const char *get_bool_name(int val);
static int opt_get_array(const AVOption *option, void *field, uint8_t **out);

#define FF_RENDER_PTR(v) ((void *)(uintptr_t)(v))

bool ff_vive_render_find(uint64_t object, uint64_t name, uint64_t flags, uint64_t *option, uint64_t *owner)
{
    void *target = NULL;
    *option = (uintptr_t)av_opt_find2(FF_RENDER_PTR(object), FF_RENDER_PTR(name), NULL, 0, flags, &target);
    *owner = (uintptr_t)target;
    return true;
}

bool ff_vive_render_properties(uint64_t option, uint64_t *kind, uint64_t *offset, uint64_t *attrs)
{
    const AVOption *o = FF_RENDER_PTR(option);
    *kind = o->type;
    *offset = (int64_t)o->offset;
    *attrs = o->flags;
    return true;
}

bool ff_vive_render_deprecated(uint64_t object, uint64_t option, uint64_t name)
{
    const AVOption *o = FF_RENDER_PTR(option);
    av_log(FF_RENDER_PTR(object), AV_LOG_WARNING, "The \"%s\" option is deprecated: %s\n",
           (const char *)(uintptr_t)name, o->help);
    return true;
}

bool ff_vive_render_pointer(uint64_t slot, uint64_t *value)
{
    void *ptr;
    memcpy(&ptr, FF_RENDER_PTR(slot), sizeof(ptr));
    *value = (uintptr_t)ptr;
    return true;
}

bool ff_vive_render_publish(uint64_t slot, uint64_t value)
{
    *(uint8_t **)FF_RENDER_PTR(slot) = FF_RENDER_PTR(value);
    return true;
}

bool ff_vive_render_binary_size(uint64_t field, uint64_t *size)
{
    int length;
    memcpy(&length, (const uint8_t *)(uintptr_t)field + sizeof(uint8_t *), sizeof(length));
    *size = (unsigned)length;
    return true;
}

bool ff_vive_render_allocate(uint64_t size, uint64_t *out)
{
    *out = (uintptr_t)av_malloc(size);
    return true;
}

bool ff_vive_render_duplicate(uint64_t text, uint64_t *out)
{
    *out = (uintptr_t)av_strdup(text ? (const char *)(uintptr_t)text : "");
    return true;
}

bool ff_vive_render_hex(uint64_t source, uint64_t length, uint64_t buffer, uint64_t size)
{
    return vive_ff_render_hex(FF_RENDER_PTR(source), length, FF_RENDER_PTR(buffer), size);
}

bool ff_vive_render_dictionary(uint64_t data, uint64_t scratch, uint64_t *code, uint64_t *result)
{
    char *text = FF_RENDER_PTR(scratch);
    *code = (int64_t)av_dict_get_string(FF_RENDER_PTR(data), &text, '=', ':');
    *result = (uintptr_t)text;
    return true;
}

bool ff_vive_render_array(uint64_t option, uint64_t field, uint64_t out, uint64_t *code)
{
    *code = (int64_t)opt_get_array(FF_RENDER_PTR(option), FF_RENDER_PTR(field), FF_RENDER_PTR(out));
    return true;
}

/* The variadic calls retain libc's integer widths, current floating-point
 * rounding mode, locale, and full (possibly truncated) output length. */
#define FF_RENDER_PRINTF(name, type, ...)                                               \
bool ff_vive_render_##name(uint64_t buf, uint64_t size, uint64_t address, uint64_t *n)  \
{                                                                                      \
    const type *p = FF_RENDER_PTR(address);                                             \
    *n = (int64_t)snprintf(FF_RENDER_PTR(buf), size, __VA_ARGS__);                      \
    return true;                                                                       \
}

FF_RENDER_PRINTF(flags, unsigned, "0x%08X", *p)
FF_RENDER_PRINTF(int, int, "%d", *p)
FF_RENDER_PRINTF(uint, unsigned, "%u", *p)
FF_RENDER_PRINTF(int64, int64_t, "%"PRId64, *p)
FF_RENDER_PRINTF(uint64, uint64_t, "%"PRIu64, *p)
FF_RENDER_PRINTF(double, double, "%f", *p)
FF_RENDER_PRINTF(float, float, "%f", *p)
FF_RENDER_PRINTF(rational, AVRational, "%d/%d", p->num, p->den)
FF_RENDER_PRINTF(image, int, "%dx%d", p[0], p[1])
FF_RENDER_PRINTF(pixel, enum AVPixelFormat, "%s", (const char *)av_x_if_null(av_get_pix_fmt_name(*p), "none"))
FF_RENDER_PRINTF(sample, enum AVSampleFormat, "%s", (const char *)av_x_if_null(av_get_sample_fmt_name(*p), "none"))
FF_RENDER_PRINTF(color, uint8_t, "0x%02x%02x%02x%02x", p[0], p[1], p[2], p[3])
FF_RENDER_PRINTF(bool, int, "%s", get_bool_name(*p))
FF_RENDER_PRINTF(constant, AVOption, "%"PRId64, p->default_val.i64)
#undef FF_RENDER_PRINTF

bool ff_vive_render_duration(uint64_t buf, uint64_t size, uint64_t field, uint64_t *n)
{
    av_assert0(size >= 25);
    return vive_ff_render_duration(FF_RENDER_PTR(buf), size, *(const int64_t *)FF_RENDER_PTR(field), n);
}

bool ff_vive_render_layout(uint64_t buf, uint64_t size, uint64_t field, uint64_t *n)
{
    *n = (int64_t)av_channel_layout_describe(FF_RENDER_PTR(field), FF_RENDER_PTR(buf), size);
    return true;
}
#undef FF_RENDER_PTR
