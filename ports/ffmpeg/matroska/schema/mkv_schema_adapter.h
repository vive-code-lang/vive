/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_schema.h"

bool ff_vive_mkv_schema_id(uint64_t table, uint64_t i, uint64_t *id)
{
    *id = ((EbmlSyntax *)(uintptr_t)table)[i].id;
    return true;
}

bool ff_vive_mkv_schema_field(uint64_t table, uint64_t i, uint64_t data, uint64_t *id,
                              uint64_t *kind, uint64_t *cell, uint64_t *stride, uint64_t *value)
{
    EbmlSyntax *row = (EbmlSyntax *)(uintptr_t)table + i;
    *id = row->id;
    *kind = row->type;
    *cell = data + row->data_offset;
    *stride = row->list_elem_size;
    switch (row->type) {
    case EBML_STR:
    case EBML_UTF8: *value = (uintptr_t)row->def.s; break;
    case EBML_NEST:
    case EBML_LEVEL1: *value = (uintptr_t)row->def.n; break;
    default: memcpy(value, &row->def, sizeof(*value)); break;
    }
    return true;
}

bool ff_vive_mkv_schema_store_bits(uint64_t cell, uint64_t bits)
{
    memcpy((void *)(uintptr_t)cell, &bits, sizeof(bits));
    return true;
}

bool ff_vive_mkv_schema_store_string(uint64_t cell, uint64_t source, uint64_t *allocated)
{
    char **dst = (char **)(uintptr_t)cell;
    *dst = av_strdup((const char *)(uintptr_t)source);
    *allocated = !!*dst;
    return true;
}

bool ff_vive_mkv_schema_level_row(uint64_t context, uint64_t i, uint64_t *address,
                                  uint64_t *id, uint64_t *position)
{
    MatroskaDemuxContext *m = (MatroskaDemuxContext *)(uintptr_t)context;
    MatroskaLevel1Element *elem = &m->level1_elems[i];
    *address = (uintptr_t)elem;
    *id = elem->id;
    *position = elem->pos;
    return true;
}

bool ff_vive_mkv_schema_new_level(uint64_t context, uint64_t i, uint64_t id, uint64_t *address)
{
    MatroskaDemuxContext *m = (MatroskaDemuxContext *)(uintptr_t)context;
    MatroskaLevel1Element *elem = &m->level1_elems[i];
    m->num_level1_elems++;
    *elem = (MatroskaLevel1Element){ .id = id };
    *address = (uintptr_t)elem;
    return true;
}

bool ff_vive_mkv_schema_full_levels(uint64_t context)
{
    av_log(((MatroskaDemuxContext *)(uintptr_t)context)->ctx, AV_LOG_ERROR, "Too many level1 elements.\n");
    return true;
}

bool ff_vive_mkv_schema_current_length(uint64_t context, uint64_t *length)
{
    MatroskaDemuxContext *m = (MatroskaDemuxContext *)(uintptr_t)context;
    *length = m->levels[m->num_levels - 1].length;
    return true;
}

bool ff_vive_mkv_schema_pop(uint64_t context)
{
    ((MatroskaDemuxContext *)(uintptr_t)context)->num_levels--;
    return true;
}

bool ff_vive_mkv_schema_parse_element(uint64_t context, uint64_t table, uint64_t data, uint64_t *status)
{
    *status = ebml_parse((MatroskaDemuxContext *)(uintptr_t)context,
                         (EbmlSyntax *)(uintptr_t)table, (void *)(uintptr_t)data);
    return true;
}

bool ff_vive_mkv_schema_release_string(uint64_t cell)
{
    av_freep((void *)(uintptr_t)cell);
    return true;
}

bool ff_vive_mkv_schema_release_buffer(uint64_t cell)
{
    av_buffer_unref(&((EbmlBin *)(uintptr_t)cell)->buf);
    return true;
}

bool ff_vive_mkv_schema_list_storage(uint64_t cell, uint64_t *first, uint64_t *count)
{
    EbmlList *list = (EbmlList *)(uintptr_t)cell;
    *first = (uintptr_t)list->elem;
    *count = list->nb_elem;
    return true;
}

bool ff_vive_mkv_schema_release_list(uint64_t cell)
{
    EbmlList *list = (EbmlList *)(uintptr_t)cell;
    av_freep(&list->elem);
    list->nb_elem = 0;
    list->alloc_elem_size = 0;
    return true;
}

bool ff_vive_mkv_schema_release_child(uint64_t table, uint64_t data)
{
    return vive_mkv_schema_release(table, data);
}

static EbmlSyntax *ebml_parse_id(EbmlSyntax *syntax, uint32_t id)
{
    uint64_t index;
    vive_mkv_schema_index((uintptr_t)syntax, id, &index);
    return syntax + index;
}

static int ebml_parse_nest(MatroskaDemuxContext *m, EbmlSyntax *syntax, void *data)
{
    uint64_t status;
    if (!vive_mkv_schema_nest((uintptr_t)m, (uintptr_t)syntax, (uintptr_t)data,
                              AVERROR(ENOMEM), LEVEL_ENDED, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static MatroskaLevel1Element *mkv_schema_level1(MatroskaDemuxContext *m, uint32_t id, int64_t pos)
{
    uint64_t entry;
    if (!vive_mkv_schema_level((uintptr_t)m, id, pos, m->num_level1_elems,
                               FF_ARRAY_ELEMS(m->level1_elems), &entry))
        return NULL;
    return (MatroskaLevel1Element *)(uintptr_t)entry;
}
