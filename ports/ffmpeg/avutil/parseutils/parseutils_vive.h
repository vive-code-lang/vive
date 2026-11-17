/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_parseutils.h"
#include "parse_colors.h"
#include "../overlap_view.h"
#include "libavutil/intfloat.h"

typedef struct {
    const char *text;
    size_t size;
    int log_offset;
    void *log_ctx;
} VpuInput;

bool ff_vpu_long(uint64_t handle, uint64_t at, uint64_t *value, uint64_t *next)
{
    const VpuInput *p = (const void *)(uintptr_t)handle;
    char *tail;
    *value = (int)strtol(p->text + at, &tail, 10);
    *next = tail - p->text;
    return true;
}

bool ff_vpu_expression(uint64_t handle, uint64_t *bits, uint64_t *status)
{
    const VpuInput *p = (const void *)(uintptr_t)handle;
    double value;
    *status = av_expr_parse_and_eval(&value, p->text, NULL, NULL, NULL, NULL, NULL, NULL,
                                     NULL, p->log_offset, p->log_ctx);
    *bits = av_double2int(value);
    return true;
}

bool ff_vpu_rational(uint64_t bits, uint64_t bound, uint64_t *num, uint64_t *den)
{
    AVRational q = av_d2q(av_int2double(bits), (int)bound);
    *num = q.num;
    *den = q.den;
    return true;
}

static void vpu_publish_ratio(AVRational *q, uint64_t mask, uint64_t n, uint64_t d)
{
    if (mask & 1) q->num = (int)n;
    if (mask & 2) q->den = (int)d;
}

int av_parse_ratio(AVRational *q, const char *text, int bound, int log_offset, void *log_ctx)
{
    VpuInput ctx = { text, strlen(text), log_offset, log_ctx };
    uint64_t mask, n, d, status;
    av_assert0(vive_pu_ratio((const uint8_t *)text, ctx.size, (uintptr_t)&ctx, bound,
                             &mask, &n, &d, &status));
    vpu_publish_ratio(q, mask, n, d);
    return (int)status;
}

int av_parse_video_rate(AVRational *q, const char *text)
{
    VpuInput ctx = { text, strlen(text), AV_LOG_MAX_OFFSET, NULL };
    uint64_t mask, n, d, status;
    av_assert0(vive_pu_video_rate((const uint8_t *)text, ctx.size, (uintptr_t)&ctx,
                                  &mask, &n, &d, &status));
    vpu_publish_ratio(q, mask, n, d);
    return (int)status;
}

int av_parse_video_size(int *width, int *height, const char *text)
{
    VpuInput ctx = { text, strlen(text), 0, NULL };
    uint64_t w, h;
    if (!vive_pu_video_size((const uint8_t *)text, ctx.size, (uintptr_t)&ctx, &w, &h))
        return AVERROR(EINVAL);
    *width = (int)w;
    *height = (int)h;
    return 0;
}

bool ff_vpu_color_number(uint64_t handle, uint64_t at, uint64_t size, uint64_t mode,
                         uint64_t *value, uint64_t *consumed)
{
    const VpuInput *p = (const void *)(uintptr_t)handle;
    char field[128], *tail;
    memcpy(field, p->text + at, size);
    field[size] = 0;
    if (!mode)
        *value = strtoul(field, &tail, 16);
    else if (mode == 1)
        *value = av_double2int((double)strtoul(field, &tail, 16));
    else
        *value = av_double2int(strtod(field, &tail));
    *consumed = (uint64_t)(tail - field);
    return true;
}

bool ff_vpu_alpha_byte(uint64_t bits, uint64_t *byte)
{
    *byte = (uint8_t)av_int2double(bits);
    return true;
}

bool ff_vpu_random_color(uint64_t *rgba)
{
    *rgba = av_get_random_seed();
    return true;
}

bool ff_vpu_color_error(uint64_t handle, uint64_t error, uint64_t at, uint64_t size)
{
    const VpuInput *p = (const void *)(uintptr_t)handle;
    if (error == 1)
        av_log(p->log_ctx, AV_LOG_ERROR, "Invalid 0xRRGGBB[AA] color string: '%.*s'\n",
               (int)size, p->text + at);
    else if (error == 2)
        av_log(p->log_ctx, AV_LOG_ERROR, "Cannot find color '%.*s'\n", (int)size, p->text + at);
    else
        av_log(p->log_ctx, AV_LOG_ERROR, "Invalid alpha value specifier '%.*s' in '%.*s'\n",
               (int)size, p->text + at, (int)FFMIN(p->size, INT_MAX), p->text);
    return true;
}

const char *av_get_known_color_name(int index, const uint8_t **rgb)
{
    uint64_t off;
    if (!vive_pu_color_index((const uint8_t *)color_table, sizeof(color_table),
                             sizeof(ColorEntry), (unsigned)index, &off))
        return NULL;
    const ColorEntry *entry = (const void *)((const uint8_t *)color_table + off);
    if (rgb)
        *rgb = entry->rgb_color;
    return entry->name;
}

int av_parse_color(uint8_t *dst, const char *text, int size, void *log_ctx)
{
    VpuInput ctx = { text, size < 0 ? strlen(text) : av_strnlen(text, size), 0, log_ctx };
    uint64_t rgba, mask, code;
    av_assert0(vive_pu_color((const uint8_t *)color_table, sizeof(color_table), sizeof(ColorEntry),
                             (const uint8_t *)ctx.text, ctx.size, (uintptr_t)&ctx, size,
                             &rgba, &mask, &code));
    if (mask & 2) {
        dst[0] = rgba >> 24;
        dst[1] = rgba >> 16;
        dst[2] = rgba >> 8;
    }
    dst[3] = rgba;
    return (int)code;
}

bool ff_vpu_tail_octet(uint64_t handle, uint64_t at, uint64_t *byte)
{
    *byte = ((const uint8_t *)(uintptr_t)handle)[at];
    return true;
}

int av_find_info_tag(char *arg, int capacity, const char *key, const char *input)
{
    uint8_t name[128];
    uint64_t found;
    uintptr_t input_tail, key_tail;
    uint8_t *out = (uint8_t *)arg;
    size_t room = FFMAX(capacity, 1);
    FFViveOverlapView i = ff_vive_overlap_cstring((const uint8_t *)input, strlen(input), out, room, &input_tail);
    FFViveOverlapView k = ff_vive_overlap_cstring((const uint8_t *)key, strlen(key), out, room, &key_tail);
    av_assert0(vive_pu_find_tag(i.prefix, i.before, i.suffix, i.after, k.prefix, k.before, k.suffix, k.after,
                                out, room, name, sizeof(name), i.middle, i.shared, input_tail,
                                k.middle, k.shared, key_tail, &found));
    return found;
}
