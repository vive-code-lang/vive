/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/crc.h"

typedef bool (*Update)(const uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_mp3_tag_crc(const uint8_t *, size_t, uint64_t, uint64_t *);
extern bool seek_selected_vive_mp3_tag_crc(const uint8_t *, size_t, uint64_t, uint64_t *);
extern bool byte_mp3_tag_crc(const uint8_t *, size_t, uint64_t, uint64_t *);

static bool stock_crc(const uint8_t *src, size_t size, uint64_t seed, uint64_t *out)
{
    *out = av_crc(av_crc_get_table(AV_CRC_16_ANSI_LE), seed, src, size);
    return true;
}

static Update captured;

static bool trace_crc(const uint8_t *src, size_t size, uint64_t seed, uint64_t *out)
{
    bool accepted = captured(src, size, seed, out);
    fprintf(stderr, "mp3-history chunk %zu %" PRIu64 " %" PRIu64 "\n", size, seed, *out);
    return accepted;
}

bool history_crc(const uint8_t *src, size_t size, uint64_t seed, uint64_t *out)
{
    static Update update;
    if (!update) {
        const char *arm = getenv("VIVE_MP3_CRC");
        if (!arm || !strcmp(arm, "word"))
            update = vive_mp3_tag_crc;
        else if (!strcmp(arm, "prior"))
            update = seek_selected_vive_mp3_tag_crc;
        else if (!strcmp(arm, "byte"))
            update = byte_mp3_tag_crc;
        else if (!strcmp(arm, "stock"))
            update = stock_crc;
        else
            abort();
        if (getenv("VIVE_MP3_CRC_CHUNKS")) {
            captured = update;
            update = trace_crc;
        }
        if (getenv("VIVE_MP3_TRACE"))
            fprintf(stderr, "mp3-history crc %s\n", arm ? arm : "word");
    }
    return update(src, size, seed, out);
}
