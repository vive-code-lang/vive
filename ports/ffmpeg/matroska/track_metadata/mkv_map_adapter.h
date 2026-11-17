/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_track_metadata.h"

typedef struct MkvMap {
    AVFormatContext *format;
    AVStream *stream;
    MatroskaBlockAdditionMapping *rows;
} MkvMap;

static MkvMap *mkv_map_ref(uint64_t h) { return (MkvMap *)(uintptr_t)h; }

bool ff_vive_mkv_map_row(uint64_t h, uint64_t i, uint64_t *kind, uint64_t *value)
{
    const MatroskaBlockAdditionMapping *m = &mkv_map_ref(h)->rows[i];
    *kind = m->type;
    *value = m->value;
    return true;
}

bool ff_vive_mkv_map_dolby(uint64_t h, uint64_t i, uint64_t *status)
{
    MkvMap *map = mkv_map_ref(h);
    EbmlBin *bin = &map->rows[i].extradata;
    *status = ff_isom_parse_dvcc_dvvc(map->format, map->stream, bin->data, bin->size);
    return true;
}

bool ff_vive_mkv_map_report(uint64_t h, uint64_t i, uint64_t event, uint64_t strict)
{
    MkvMap *map = mkv_map_ref(h);
    const MatroskaBlockAdditionMapping *m = &map->rows[i];
    const char *name = m->name ? m->name : "";
    int level = strict ? AV_LOG_ERROR : AV_LOG_WARNING;
    switch (event) {
    case 0: av_log(map->format, AV_LOG_DEBUG,
                   "Explicit block Addition Mapping type \"Use BlockAddIDValue\", value %"PRIu64", name \"%s\" found.\n", m->value, name); break;
    case 1: av_log(map->format, level,
                   "Invalid Block Addition Value 0x%"PRIx64" for Block Addition Mapping Type 0x%"PRIx64", name \"%s\"\n", m->value, m->type, name); break;
    case 2: av_log(map->format, AV_LOG_DEBUG,
                   "Unknown Block Addition Mapping type 0x%"PRIx64", value %"PRIu64", name \"%s\"\n", m->type, m->value, name); break;
    case 3: av_log(map->format, level,
                   "Invalid Block Addition value 0x%"PRIu64" for unknown Block Addition Mapping type %"PRIx64", name \"%s\"\n", m->value, m->type, name); break;
    }
    return true;
}
