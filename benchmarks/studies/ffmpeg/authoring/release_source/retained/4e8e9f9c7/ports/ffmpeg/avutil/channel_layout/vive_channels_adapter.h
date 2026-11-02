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
