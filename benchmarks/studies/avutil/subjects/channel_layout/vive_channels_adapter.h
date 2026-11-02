/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <vive_channels.h>

static const struct channel_name channel_special[] = {
    { "NONE", "none" }, { "UNK", "unknown" }, { "UNSD", "unused" },
    { "USR", "user " }, { "AMBI", "ambisonic ACN " },
};

static void vive_channel_print(AVBPrint *bp, enum AVChannel id, size_t detail)
{
    uint8_t text[64];
    uint64_t n;
    av_assert0(vive_channel_text((const uint8_t *)channel_names, sizeof(channel_names),
                                 (const uint8_t *)channel_special, sizeof(channel_special),
                                 sizeof(*channel_names), detail, (uint32_t)id, text, sizeof(text), &n));
    av_bprint_append_data(bp, (const char *)text, n);
}

static enum AVChannel vive_channel_id(const char *str)
{
    uint64_t id, range;
    av_assert0(vive_channel_parse((const uint8_t *)str, strlen(str),
                                  (const uint8_t *)channel_names, sizeof(channel_names),
                                  sizeof(*channel_names), LONG_MAX, &id, &range));
    if (range)
        errno = ERANGE;
    return (enum AVChannel)(int32_t)id;
}

/* AVChannelCustom's signed enum is the first word of its public ABI. */
_Static_assert(offsetof(AVChannelCustom, id) == 0 && sizeof(enum AVChannel) == sizeof(uint32_t),
               "expected FFmpeg's 32-bit AVChannel record layout");

static const uint8_t *vive_custom_map(const AVChannelLayout *l)
{
    return l->order == AV_CHANNEL_ORDER_CUSTOM ? (const uint8_t *)l->u.map : NULL;
}

static size_t vive_custom_size(const AVChannelLayout *l)
{
    return vive_custom_map(l) && l->nb_channels > 0 ? (size_t)l->nb_channels * sizeof(AVChannelCustom) : 0;
}

static uint64_t vive_layout_mask(const AVChannelLayout *l)
{
    return l->order == AV_CHANNEL_ORDER_NATIVE || l->order == AV_CHANNEL_ORDER_AMBISONIC ? l->u.mask : 0;
}

#define VIVE_LAYOUT_PART(l) vive_custom_map(l), vive_custom_size(l), (l)->order, \
                            (uint32_t)(l)->nb_channels, vive_layout_mask(l)
#define VIVE_LAYOUT(l) VIVE_LAYOUT_PART(l), sizeof(AVChannelCustom), HAVE_BIGENDIAN
