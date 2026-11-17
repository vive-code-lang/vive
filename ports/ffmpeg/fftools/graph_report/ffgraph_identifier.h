/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct {
    const GraphPrintContext *gpc;
    const char *key, *value;
    int section;
    AVBPrint buffer;
} FFGraphId;

#define FG_ID(x) ((FFGraphId *)(uintptr_t)(x))

bool ffgraph_id_begin(uint64_t job)
{
    av_bprint_init(&FG_ID(job)->buffer, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}
bool ffgraph_id_prefix(uint64_t job)
{
    FFGraphId *id = FG_ID(job);
    av_bprintf(&id->buffer, "G%d_", id->gpc->id_prefix_num);
    return true;
}
bool ffgraph_id_span(uint64_t job, uint64_t at, uint64_t count, uint64_t literal)
{
    FFGraphId *id = FG_ID(job);
    if (literal)
        av_bprint_append_data(&id->buffer, id->value + at, count);
    else
        av_bprint_chars(&id->buffer, '_', count);
    return true;
}
bool ffgraph_id_field(uint64_t job)
{
    FFGraphId *id = FG_ID(job);
    avtext_print_string(id->gpc->tfc, id->key, id->buffer.str, 0);
    return true;
}
bool ffgraph_id_header(uint64_t job)
{
    FFGraphId *id = FG_ID(job);
    AVTextFormatSectionContext ctx = { .context_id = id->buffer.str };
    avtext_print_section_header(id->gpc->tfc, &ctx, id->section);
    return true;
}
bool ffgraph_id_close(uint64_t job)
{
    av_bprint_finalize(&FG_ID(job)->buffer, NULL);
    return true;
}

static void print_sanizied_id(const GraphPrintContext *gpc, const char *key, const char *value, int skip)
{
    FFGraphId id = { .gpc = gpc, .key = key, .value = value };
    vive_ffmpeg_graph_identifier((uintptr_t)&id, (const uint8_t *)value, value ? strlen(value) : 0,
                                 !!value, 0, (uintptr_t)key, skip);
}

static void print_section_header_id(const GraphPrintContext *gpc, int section, const char *value, int skip)
{
    FFGraphId id = { .gpc = gpc, .value = value, .section = section };
    vive_ffmpeg_graph_identifier((uintptr_t)&id, (const uint8_t *)value, value ? strlen(value) : 0,
                                 !!value, 1, 0, skip);
}
#undef FG_ID
