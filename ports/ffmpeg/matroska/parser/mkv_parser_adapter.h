/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_parser.h"

static MatroskaDemuxContext *mkv_p_context(uint64_t word)
{
    return (MatroskaDemuxContext *)(uintptr_t)word;
}

static AVIOContext *mkv_p_io(uint64_t word)
{
    return (AVIOContext *)(uintptr_t)word;
}

static EbmlSyntax *mkv_p_row(uint64_t word)
{
    return (EbmlSyntax *)(uintptr_t)word;
}

bool ff_vive_mkv_p_context(uint64_t context, uint64_t *io, uint64_t *current, uint64_t *live)
{
    MatroskaDemuxContext *m = mkv_p_context(context);
    *io = (uintptr_t)m->ctx->pb;
    *current = m->current_id;
    *live = m->is_live;
    return true;
}

bool ff_vive_mkv_p_io(uint64_t io, uint64_t *pos, uint64_t *eof, uint64_t *error)
{
    AVIOContext *pb = mkv_p_io(io);
    *pos = avio_tell(pb);
    *eof = pb->eof_reached;
    *error = pb->error;
    return true;
}

bool ff_vive_mkv_p_top(uint64_t context, uint64_t *depth, uint64_t *start, uint64_t *length)
{
    MatroskaDemuxContext *m = mkv_p_context(context);
    const MatroskaLevel *level = m->num_levels ? &m->levels[m->num_levels-1] : NULL;
    *depth = m->num_levels;
    *start = level ? level->start : 0;
    *length = level ? level->length : 0;
    return true;
}

bool ff_vive_mkv_p_pop(uint64_t context)
{
    mkv_p_context(context)->num_levels--;
    return true;
}

bool ff_vive_mkv_p_id(uint64_t context, uint64_t io, uint64_t *status, uint64_t *number)
{
    *number = 0;
    *status = ebml_read_num(mkv_p_context(context), mkv_p_io(io), 4, number, 0);
    return true;
}

bool ff_vive_mkv_p_set_id(uint64_t context, uint64_t id)
{
    mkv_p_context(context)->current_id = id;
    return true;
}

bool ff_vive_mkv_p_lookup(uint64_t table, uint64_t id, uint64_t *row, uint64_t *known,
                          uint64_t *kind, uint64_t *parent)
{
    EbmlSyntax *entry = ebml_parse_id(mkv_p_row(table), id);
    *row = (uintptr_t)entry;
    *known = entry->id;
    *kind = entry->type;
    *parent = entry->id ? 0 : (uintptr_t)entry->def.n;
    return true;
}

bool ff_vive_mkv_p_location(uint64_t row, uint64_t data, uint64_t *cell, uint64_t *stride)
{
    EbmlSyntax *entry = mkv_p_row(row);
    *cell = data + entry->data_offset;
    *stride = entry->list_elem_size;
    return true;
}

bool ff_vive_mkv_p_list_count(uint64_t cell, uint64_t *count)
{
    *count = (unsigned)((EbmlList *)(uintptr_t)cell)->nb_elem;
    return true;
}

bool ff_vive_mkv_p_append(uint64_t cell, uint64_t stride, uint64_t count, uint64_t *dest)
{
    EbmlList *list = (EbmlList *)(uintptr_t)cell;
    char *storage = av_fast_realloc(list->elem, &list->alloc_elem_size, count * stride);
    *dest = 0;
    if (storage) {
        list->elem = storage;
        void *item = storage + list->nb_elem * stride;
        *dest = (uintptr_t)memset(item, 0, stride);
        list->nb_elem = count;
    }
    return true;
}

bool ff_vive_mkv_p_length(uint64_t context, uint64_t io, uint64_t *status, uint64_t *length)
{
    *length = 0;
    *status = ebml_read_length(mkv_p_context(context), mkv_p_io(io), length);
    return true;
}

bool ff_vive_mkv_p_recovery(uint64_t context, uint64_t *seekable, uint64_t *unknown, uint64_t *pos)
{
    MatroskaDemuxContext *m = mkv_p_context(context);
    *seekable = m->ctx->pb->seekable & AVIO_SEEKABLE_NORMAL;
    *unknown = m->unknown_count;
    *pos = m->resync_pos;
    return true;
}

bool ff_vive_mkv_p_unknowns(uint64_t context, uint64_t count)
{
    mkv_p_context(context)->unknown_count = count;
    return true;
}

bool ff_vive_mkv_p_good_pos(uint64_t context, uint64_t pos)
{
    mkv_p_context(context)->resync_pos = pos;
    return true;
}

bool ff_vive_mkv_p_log(uint64_t context, uint64_t event, uint64_t tag, uint64_t pos,
                       uint64_t length, uint64_t a, uint64_t b)
{
    void *ctx = mkv_p_context(context)->ctx;
    const uint32_t id = tag;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_ERROR, "File ended prematurely at pos. %"PRIu64" (0x%"PRIx64")\n", pos, pos); break;
    case 1: av_log(ctx, AV_LOG_DEBUG, "Unknown entry 0x%"PRIX32" at pos. %"PRId64"\n", id, (int64_t)pos); break;
    case 2: av_log(ctx, AV_LOG_ERROR, "Element at 0x%"PRIx64" ending at 0x%"PRIx64" exceeds containing master element ending at 0x%"PRIx64"\n", pos, a, b); break;
    case 3: av_log(ctx, AV_LOG_ERROR, "Unknown-sized element at 0x%"PRIx64" inside parent with finite size\n", pos); break;
    case 4: av_log(ctx, AV_LOG_WARNING, "Found unknown-length element 0x%"PRIX32" other than a cluster at 0x%"PRIx64". Spec-incompliant, but parsing will nevertheless be attempted.\n", id, pos); break;
    case 5: av_log(ctx, AV_LOG_ERROR, "Invalid length 0x%"PRIx64" > 0x%"PRIx64" for element with ID 0x%"PRIX32" at 0x%"PRIx64"\n", length, a, id, pos); break;
    case 6: av_log(ctx, AV_LOG_ERROR, "Element with ID 0x%"PRIX32" at pos. 0x%"PRIx64" has unknown length, yet the length of an element of its type must be known.\n", id, pos); break;
    case 7: av_log(ctx, AV_LOG_ERROR, "Found unknown-length element with ID 0x%"PRIX32" at pos. 0x%"PRIx64" for which no syntax for parsing is available.\n", id, pos); break;
    case 8: av_log(ctx, AV_LOG_ERROR, "Unknown element %"PRIX32" at pos. 0x%"PRIx64" with length 0x%"PRIx64" considered as invalid data. Last known good position 0x%"PRIx64", %d unknown elements in a row\n", id, pos, length, a, (int)b); break;
    case 9: av_log(ctx, AV_LOG_ERROR, "Duplicate element\n"); break;
    case 10: av_log(ctx, AV_LOG_ERROR, "Invalid element\n"); break;
    case 11: av_log(ctx, AV_LOG_ERROR, "Read error\n"); break;
    case 12: av_log(ctx, AV_LOG_ERROR, "File ended prematurely\n"); break;
    }
    return true;
}

#define MKV_FIELD_READER(name, reader, member, ctype) \
bool ff_vive_mkv_p_##name(uint64_t io, uint64_t row, uint64_t size, uint64_t dest, uint64_t *status) \
{ \
    *status = reader(mkv_p_io(io), size, mkv_p_row(row)->def.member, (ctype *)(uintptr_t)dest); \
    return true; \
}
MKV_FIELD_READER(uint, ebml_read_uint, u, uint64_t)
MKV_FIELD_READER(sint, ebml_read_sint, i, int64_t)
MKV_FIELD_READER(float, ebml_read_float, f, double)
MKV_FIELD_READER(text, ebml_read_ascii, s, char *)
#undef MKV_FIELD_READER

bool ff_vive_mkv_p_binary(uint64_t io, uint64_t size, uint64_t pos, uint64_t dest, uint64_t *status)
{
    *status = ebml_read_binary(mkv_p_io(io), size, pos, (EbmlBin *)(uintptr_t)dest);
    return true;
}

#if CONFIG_LIBVIVE_MKVSEEK
#include "mkv_cue_adapter.h"
#endif

bool ff_vive_mkv_p_cue(uint64_t context, uint64_t pos, uint64_t size, uint64_t dest, uint64_t *consumed)
{
#if CONFIG_LIBVIVE_MKVSEEK
    *consumed = matroska_buffered_cue(mkv_p_context(context), pos, size, (MatroskaIndex *)(uintptr_t)dest);
#else
    *consumed = 0;
#endif
    return true;
}

bool ff_vive_mkv_p_open(uint64_t context, uint64_t length, uint64_t pos, uint64_t *status)
{
    *status = ebml_read_master(mkv_p_context(context), length, pos);
    return true;
}

bool ff_vive_mkv_p_segment(uint64_t context, uint64_t pos)
{
    mkv_p_context(context)->segment_start = pos;
    return true;
}

bool ff_vive_mkv_p_cues(uint64_t context)
{
    mkv_p_context(context)->cues_parsing_deferred = 0;
    return true;
}

bool ff_vive_mkv_p_occurrence(uint64_t context, uint64_t id, uint64_t pos, uint64_t *entry, uint64_t *saved)
{
    MatroskaLevel1Element *level = matroska_find_level1_elem(mkv_p_context(context), id, pos);
    *entry = (uintptr_t)level;
    *saved = level ? level->pos : 0;
    return true;
}

bool ff_vive_mkv_p_mark(uint64_t entry, uint64_t pos)
{
    MatroskaLevel1Element *level = (MatroskaLevel1Element *)(uintptr_t)entry;
    level->pos = pos;
    level->parsed = 1;
    return true;
}

bool ff_vive_mkv_p_nested(uint64_t context, uint64_t row, uint64_t dest, uint64_t *status)
{
    *status = ebml_parse_nest(mkv_p_context(context), mkv_p_row(row)->def.n, (void *)(uintptr_t)dest);
    return true;
}

bool ff_vive_mkv_p_limit(uint64_t io, uint64_t length, uint64_t *result)
{
    *result = ffio_limit(mkv_p_io(io), length);
    return true;
}

bool ff_vive_mkv_p_skip(uint64_t io, uint64_t length, uint64_t *result)
{
    *result = avio_skip(mkv_p_io(io), length);
    return true;
}

bool ff_vive_mkv_p_skip_last(uint64_t io)
{
    avio_r8(mkv_p_io(io));
    return true;
}

bool ff_vive_mkv_p_counted(uint64_t row, uint64_t dest, uint64_t *enabled, uint64_t *count)
{
    *enabled = mkv_p_row(row)->is_counted;
    *count = *enabled ? ((CountedElement *)(uintptr_t)dest)->count : 0;
    return true;
}

bool ff_vive_mkv_p_save_count(uint64_t dest, uint64_t count)
{
    ((CountedElement *)(uintptr_t)dest)->count = count;
    return true;
}
