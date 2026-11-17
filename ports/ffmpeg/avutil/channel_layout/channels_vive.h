/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include "libavutil/avstring.h"
#include <vive_channels.h>
#include <channel_catalog.h>

#define CHANNELS_COUNT FF_ARRAY_ELEMS(standard_layouts)
#define CHANNELS_STRIDE sizeof(AVChannelCustom)
#define CHANNELS_NAME offsetof(AVChannelCustom, name)
#define CHANNELS_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CHANNELS_LAYOUT(p) ((AVChannelLayout *)(uintptr_t)(p))

static uint64_t ch_native_mask(const AVChannelLayout *l)
{
    return l->order == AV_CHANNEL_ORDER_NATIVE || l->order == AV_CHANNEL_ORDER_AMBISONIC ? l->u.mask : 0;
}

static const uint8_t *ch_map(const AVChannelLayout *l)
{
    return l->order == AV_CHANNEL_ORDER_CUSTOM ? (const uint8_t *)l->u.map : NULL;
}
static size_t ch_map_size(const AVChannelLayout *l)
{
    return ch_map(l) && l->nb_channels > 0 ? (size_t)l->nb_channels * CHANNELS_STRIDE : 0;
}
#define CHANNELS_FIELDS(l) ch_map(l), ch_map_size(l), (l)->order, (uint32_t)(l)->nb_channels, ch_native_mask(l)
#define CHANNELS_VIEW(l) CHANNELS_FIELDS(l), CHANNELS_STRIDE, HAVE_BIGENDIAN
#define CHANNELS_LABELS (const uint8_t *)channel_names, sizeof(channel_names)
#define CHANNELS_STANDARDS (const uint8_t *)standard_names, sizeof(standard_names), sizeof(standard_names[0])

static void ch_print_id(AVBPrint *bp, enum AVChannel id, size_t field)
{
    uint8_t text[sizeof(ViveChannelLabel) + sizeof("-2147483648")];
    uint64_t n;
    av_assert0(vive_channel_text(CHANNELS_LABELS, (const uint8_t *)channel_special, sizeof(channel_special),
                                 sizeof(ViveChannelLabel), field, (uint32_t)id, text, sizeof(text), &n));
    av_bprint_append_data(bp, (const char *)text, n);
}

void av_channel_name_bprint(AVBPrint *bp, enum AVChannel id) { ch_print_id(bp, id, 0); }
void av_channel_description_bprint(AVBPrint *bp, enum AVChannel id) { ch_print_id(bp, id, offsetof(ViveChannelLabel, detail)); }

static int ch_print_length(AVBPrint *bp)
{
    uint64_t n;
    return vive_channel_print_length(bp->len, &n) ? (int)n : AVERROR(ERANGE);
}
static int ch_print_string(char *buf, size_t n, enum AVChannel id, size_t field)
{
    AVBPrint bp;
    if (!vive_channel_can_print(CHANNELS_WORD(buf), n))
        return AVERROR(EINVAL);
    av_bprint_init_for_buffer(&bp, buf, n);
    ch_print_id(&bp, id, field);
    return ch_print_length(&bp);
}
int av_channel_name(char *buf, size_t n, enum AVChannel id) { return ch_print_string(buf, n, id, 0); }
int av_channel_description(char *buf, size_t n, enum AVChannel id)
{
    return ch_print_string(buf, n, id, offsetof(ViveChannelLabel, detail));
}
/* C permits libc to set EINVAL when strtol makes no conversion. Darwin
 * does so; glibc leaves an existing errno untouched. An empty strtol
 * performs that libc-specific observation after Surface parses the text. */
static void ch_number_errno(unsigned event)
{
    if (event == 1) errno = ERANGE;
    else if (event == 2) {
        char *end;
        (void)strtol("", &end, 10);
    } else if (event == 3) errno = EINVAL;
}
enum AVChannel av_channel_from_string(const char *str)
{
    uint64_t id, overflow;
    av_assert0(vive_channel_parse((const uint8_t *)str, strlen(str), CHANNELS_LABELS,
                                  sizeof(ViveChannelLabel), LONG_MAX, &id, &overflow));
    ch_number_errno(overflow);
    return (enum AVChannel)(uint32_t)id;
}

enum AVChannel av_channel_layout_channel_from_index(const AVChannelLayout *l, unsigned index)
{
    uint64_t id;
    return vive_channel_at(CHANNELS_VIEW(l), index, &id) ? (enum AVChannel)(uint32_t)id : AV_CHAN_NONE;
}
int av_channel_layout_index_from_channel(const AVChannelLayout *l, enum AVChannel id)
{
    uint64_t i;
    return vive_channel_index(CHANNELS_VIEW(l), (uint32_t)id, &i) && i != UINT32_MAX ? (int)i : AVERROR(EINVAL);
}
int av_channel_layout_index_from_string(const AVChannelLayout *l, const char *str)
{
    uint64_t index, overflow;
    if (!vive_channel_index_string(CHANNELS_VIEW(l), (const uint8_t *)str, strlen(str), CHANNELS_LABELS,
                                   sizeof(ViveChannelLabel), LONG_MAX, CHANNELS_NAME, &index, &overflow))
        return AVERROR(EINVAL);
    ch_number_errno(overflow >> 2);
    ch_number_errno(overflow & 3);
    return index == UINT32_MAX ? AVERROR(EINVAL) : (int)index;
}
enum AVChannel av_channel_layout_channel_from_string(const AVChannelLayout *l, const char *str)
{
    int index = av_channel_layout_index_from_string(l, str);
    return index < 0 ? AV_CHAN_NONE : av_channel_layout_channel_from_index(l, index);
}
int av_channel_layout_check(const AVChannelLayout *l)
{
    uint64_t valid;
    return vive_channel_valid(CHANNELS_VIEW(l), &valid) && valid;
}
uint64_t av_channel_layout_subset(const AVChannelLayout *l, uint64_t mask)
{
    uint64_t result;
    return vive_channel_subset(CHANNELS_VIEW(l), mask, &result) ? result : 0;
}
int av_channel_layout_compare(const AVChannelLayout *a, const AVChannelLayout *b)
{
    uint64_t different;
    return !vive_channel_compare(CHANNELS_FIELDS(a), CHANNELS_FIELDS(b), CHANNELS_STRIDE,
                                 HAVE_BIGENDIAN, &different) || different;
}
int av_channel_layout_ambisonic_order(const AVChannelLayout *l)
{
    uint64_t degree;
    return vive_channel_ambi_order(CHANNELS_VIEW(l), &degree) && degree != UINT32_MAX ? (int)degree : AVERROR(EINVAL);
}
int av_channel_layout_from_mask(AVChannelLayout *l, uint64_t mask)
{
    uint64_t count;
    if (!vive_channel_mask_count(mask, &count)) return AVERROR(EINVAL);
    l->order = AV_CHANNEL_ORDER_NATIVE;
    l->nb_channels = count;
    l->u.mask = mask;
    return 0;
}
void av_channel_layout_default(AVChannelLayout *l, int count)
{
    uint64_t index;
    av_assert0(vive_channel_standard_lookup((uint32_t)count, CHANNELS_COUNT, 1, &index));
    if (index != UINT32_MAX) {
        *l = standard_layouts[index];
    } else {
        l->order = AV_CHANNEL_ORDER_UNSPEC;
        l->nb_channels = count;
    }
}
const AVChannelLayout *av_channel_layout_standard(void **opaque)
{
    uint64_t next;
    if (!vive_channel_standard_next(CHANNELS_WORD(*opaque), CHANNELS_COUNT, &next)) return NULL;
    *opaque = (void *)(uintptr_t)next;
    return &standard_layouts[next - 1];
}

bool ff_vive_channel_order_of(uint64_t l, uint64_t *order) { *order = CHANNELS_LAYOUT(l)->order; return true; }
bool ff_vive_channel_empty(uint64_t l) { memset(CHANNELS_LAYOUT(l), 0, sizeof(AVChannelLayout)); return true; }
bool ff_vive_channel_free_map(uint64_t l) { av_freep(&CHANNELS_LAYOUT(l)->u.map); return true; }
bool ff_vive_channel_copy_record(uint64_t dst, uint64_t src)
{
    *CHANNELS_LAYOUT(dst) = *CHANNELS_LAYOUT(src);
    return true;
}
bool ff_vive_channel_copy_map(uint64_t dst, uint64_t src)
{
    AVChannelLayout *d = CHANNELS_LAYOUT(dst), *s = CHANNELS_LAYOUT(src);
    d->u.map = av_malloc_array(s->nb_channels, CHANNELS_STRIDE);
    if (!d->u.map) return false;
    size_t bytes = (size_t)s->nb_channels * CHANNELS_STRIDE;
    av_assert0(vive_channel_copy_entries((const uint8_t *)s->u.map, bytes, (uint8_t *)d->u.map, bytes));
    return true;
}
bool ff_vive_channel_new_map(uint64_t raw, uint64_t count)
{
    AVChannelLayout *l = CHANNELS_LAYOUT(raw);
    AVChannelCustom *map = av_calloc(count, CHANNELS_STRIDE);
    uint64_t ready;
    if (!map) return false;
    av_assert0(vive_channel_setup_map((uint8_t *)map, count * CHANNELS_STRIDE, count, CHANNELS_STRIDE, HAVE_BIGENDIAN, &ready));
    l->order = AV_CHANNEL_ORDER_CUSTOM;
    l->nb_channels = count;
    l->u.map = map;
    return true;
}
void av_channel_layout_uninit(AVChannelLayout *l) { av_assert0(vive_channel_uninit(CHANNELS_WORD(l))); }
int av_channel_layout_copy(AVChannelLayout *d, const AVChannelLayout *s)
{
    uint64_t status;
    av_assert0(vive_channel_copy(CHANNELS_WORD(d), CHANNELS_WORD(s), AVERROR(ENOMEM), &status));
    return (int)status;
}
int av_channel_layout_custom_init(AVChannelLayout *l, int count)
{
    uint64_t status;
    av_assert0(vive_channel_custom(CHANNELS_WORD(l), (uint32_t)count, AVERROR(EINVAL), AVERROR(ENOMEM), &status));
    return (int)status;
}

typedef struct ViveRetype {
    AVChannelLayout *out, fresh;
} ViveRetype;
#define CHANNELS_RETYPE(p) ((ViveRetype *)(uintptr_t)(p))

bool ff_vive_channel_new_custom(uint64_t job, uint64_t count)
{
    return av_channel_layout_custom_init(&CHANNELS_RETYPE(job)->fresh, count) == 0;
}
bool ff_vive_channel_materialize(uint64_t raw)
{
    ViveRetype *j = CHANNELS_RETYPE(raw);
    uint64_t ready;
    return vive_channel_populate(CHANNELS_VIEW(j->out), (uint8_t *)j->fresh.u.map, ch_map_size(&j->fresh), &ready);
}
bool ff_vive_channel_publish_custom(uint64_t raw)
{
    ViveRetype *j = CHANNELS_RETYPE(raw);
    j->fresh.opaque = j->out->opaque;
    av_channel_layout_uninit(j->out);
    *j->out = j->fresh;
    return true;
}
bool ff_vive_channel_replace_fields(uint64_t raw, uint64_t order, uint64_t count, uint64_t mask)
{
    AVChannelLayout *l = CHANNELS_RETYPE(raw)->out;
    void *opaque = l->opaque;
    av_channel_layout_uninit(l);
    l->order = order;
    l->nb_channels = count;
    l->u.mask = mask;
    l->opaque = opaque;
    return true;
}
int av_channel_layout_retype(AVChannelLayout *l, enum AVChannelOrder requested, int flags)
{
    ViveRetype job = { .out = l };
    uint64_t result, target, mask, status;
    if (!vive_channel_retype(CHANNELS_VIEW(l), CHANNELS_NAME, (uint32_t)requested, flags, &result, &target, &mask))
        return AVERROR(EINVAL);
    av_assert0(vive_channel_apply(CHANNELS_WORD(&job), l->order, (uint32_t)l->nb_channels, result, target, mask,
                                  AVERROR(EINVAL), AVERROR(ENOSYS), AVERROR(ENOMEM), &status));
    return (int)status;
}

#define CHANNELS_PRINT(p) ((AVBPrint *)(uintptr_t)(p))
bool ff_vive_channel_put_char(uint64_t p, uint64_t ch) { av_bprint_chars(CHANNELS_PRINT(p), ch, 1); return true; }
bool ff_vive_channel_put_text(uint64_t p, const uint8_t *data, size_t n)
{
    av_bprint_append_data(CHANNELS_PRINT(p), (const char *)data, n);
    return true;
}
bool ff_vive_channel_put_word(uint64_t p, uint64_t which)
{
    av_bprintf(CHANNELS_PRINT(p), "%s", layout_fragments[which]);
    return true;
}
bool ff_vive_channel_put_id(uint64_t p, uint64_t id)
{
    av_channel_name_bprint(CHANNELS_PRINT(p), (enum AVChannel)(uint32_t)id);
    return true;
}
bool ff_vive_channel_put_standard(uint64_t p, uint64_t index)
{
    av_bprintf(CHANNELS_PRINT(p), "%s", standard_names[index]);
    return true;
}
int av_channel_layout_describe_bprint(const AVChannelLayout *l, AVBPrint *bp)
{
    uint64_t status;
    return vive_channel_describe(CHANNELS_VIEW(l), CHANNELS_NAME, CHANNELS_WORD(bp), CHANNELS_COUNT,
                                 AVERROR(EINVAL), &status) ? (int)status : AVERROR(EINVAL);
}
int av_channel_layout_describe(const AVChannelLayout *l, char *buf, size_t n)
{
    AVBPrint bp;
    if (!vive_channel_can_print(CHANNELS_WORD(buf), n)) return AVERROR(EINVAL);
    av_bprint_init_for_buffer(&bp, buf, n);
    int rc = av_channel_layout_describe_bprint(l, &bp);
    return rc < 0 ? rc : ch_print_length(&bp);
}

#include "channel_parse_abi.h"
