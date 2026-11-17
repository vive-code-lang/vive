/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_MERMAID_ADAPTER_H
#define VIVE_FFPROBE_MERMAID_ADAPTER_H
#include <mermaid_api.h>
#include "libavutil/avassert.h"
#include "fftools/resources/resman.h"

#define MM_VIEW(s) (const uint8_t *)((s) ? (s) : ""), ((s) ? strlen(s) : 0)
#define MM_ADDRESS(out) ((uint64_t)(uintptr_t)(out))

static struct section_data *ff_vive_mermaid_level(AVTextFormatContext *out)
{
    MermaidContext *m = out->priv;
    return &m->section_data[out->level];
}

static unsigned ff_vive_mermaid_presence(const struct section_data *s)
{
    return !!s->section_id | (!!s->src_id << 1) | (!!s->dest_id << 2) | (!!s->section_type << 3);
}

bool ff_vive_mermaid_append(uint64_t buffer, const uint8_t *text, size_t size)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)buffer;
    while (size > UINT_MAX) {
        av_bprint_append_data(b, (const char *)text, UINT_MAX);
        text += UINT_MAX;
        size -= UINT_MAX;
    }
    av_bprint_append_data(b, (const char *)text, size);
    return true;
}

bool ff_vive_mermaid_append_chunk(uint64_t buffer, uint8_t *text, size_t capacity, uint64_t n)
{
    return ff_vive_mermaid_append(buffer, text, n);
}

bool ff_vive_mermaid_clear(uint64_t buffer)
{
    av_bprint_clear((AVBPrint *)(uintptr_t)buffer);
    return true;
}

bool ff_vive_mermaid_flush(uint64_t address, uint64_t buffer)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    AVBPrint *b = (AVBPrint *)(uintptr_t)buffer;
    if (b->len)
        writer_put_str(out, b->str);
    av_bprint_clear(b);
    return true;
}

bool ff_vive_mermaid_reset(uint64_t address)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    MermaidContext *m = out->priv;
    struct section_data *s = ff_vive_mermaid_level(out);
    av_freep(&s->section_id);
    av_freep(&s->src_id);
    av_freep(&s->dest_id);
    av_freep(&s->section_type);
    *s = (struct section_data){0};
    m->nb_link_captions[out->level] = 0;
    return true;
}

bool ff_vive_mermaid_closed(uint64_t address, uint64_t level)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    MermaidContext *m = out->priv;
    m->section_data[level].subgraph_start_incomplete = 0;
    return true;
}

bool ff_vive_mermaid_remember(uint64_t address, uint64_t member, const uint8_t *text,
                              size_t size, uint64_t present)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    struct section_data *s = ff_vive_mermaid_level(out);
    const char **fields[] = { &s->section_id, &s->src_id, &s->dest_id, &s->section_type };
    set_str(fields[member], present ? (const char *)text : NULL);
    return true;
}

bool ff_vive_mermaid_relation(uint64_t address, uint64_t relation)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    ff_vive_mermaid_level(out)->link_type = (AVTextFormatLinkType)relation;
    return true;
}

bool ff_vive_mermaid_first_edge(uint64_t address, uint64_t *first)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    MermaidContext *m = out->priv;
    struct section_data *s = ff_vive_mermaid_level(out);
    AVBPrint key;
    av_bprint_init(&key, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_bprintf(&key, "%s--%s", s->src_id, s->dest_id);
    *first = !av_dict_get(m->link_dict, key.str, NULL, 0);
    if (*first)
        av_dict_set(&m->link_dict, key.str, key.str, 0);
    av_bprint_finalize(&key, NULL);
    return true;
}

bool ff_vive_mermaid_missing_id(uint64_t address, uint64_t shape)
{
    AVTextFormatContext *out = (AVTextFormatContext *)(uintptr_t)address;
    av_log(out, AV_LOG_ERROR, "Unable to write %s start. Missing id field. Section: %s",
           shape ? "shape" : "subgraph", out->section[out->level]->name);
    return true;
}

static void ff_vive_mermaid_document(AVTextFormatContext *out, int opening)
{
    MermaidContext *m = out->priv;
    const AVDiagramConfig *cfg = m->diagram_config;
    int er = cfg && cfg->diagram_type == AV_DIAGRAMTYPE_ENTITYRELATIONSHIP;
    const char *html = !m->create_html ? NULL : cfg ? cfg->html_template : ff_resman_get_string(FF_RESOURCE_GRAPH_HTML);
    const char *css = !opening ? NULL : cfg ? cfg->diagram_css : ff_resman_get_string(FF_RESOURCE_GRAPH_CSS);
    const char *directive = er ? init_directive_er : init_directive;
    uint64_t invalid;
    (void)theme_css_er;
    av_assert0(vive_ffprobe_mermaid_document(MM_ADDRESS(out), MM_VIEW(html), MM_VIEW(css),
                                             MM_VIEW(directive), m->create_html, er, opening, &invalid));
    if (invalid)
        av_log(out, AV_LOG_ERROR, "Unable to locate the required token (__###__) in the html template.");
}

static void mermaid_print_section_header(AVTextFormatContext *out, const void *data)
{
    MermaidContext *m = out->priv;
    const AVTextFormatSection *s = tf_get_section(out, out->level);
    const AVTextFormatSection *p;
    const AVTextFormatSectionContext *ctx;
    const char *id, *kind;
    struct section_data *v;
    uint64_t depth, style, pending;
    if (!s) return;
    if (!out->level) {
        ff_vive_mermaid_document(out, 1);
        return;
    }
    p = tf_get_parent_section(out, out->level);
    v = ff_vive_mermaid_level(out);
    /* Ordinary media sections can carry an AVFrame, packet, or stream as
       their opaque context. Only diagram schemas use a graph context. */
    ctx = (s->flags & (AV_TEXTFORMAT_SECTION_FLAG_IS_SHAPE | AV_TEXTFORMAT_SECTION_FLAG_IS_SUBGRAPH |
                       AV_TEXTFORMAT_SECTION_FLAG_HAS_LINKS | AV_TEXTFORMAT_SECTION_PRINT_TAGS)) ? data : NULL;
    id = ctx ? ctx->context_id : NULL;
    kind = ctx ? ctx->context_type : NULL;
    av_assert0(vive_ffprobe_mermaid_opening(MM_ADDRESS(out), MM_ADDRESS(&out->section_pbuf[out->level]),
        MM_VIEW(s->name), MM_VIEW(id), MM_VIEW(kind), MM_VIEW(out->section_pbuf[out->level-1].str),
        out->level, s->flags, p ? p->flags : 0, m->section_data[out->level-1].subgraph_start_incomplete,
        m->indent_level, id != NULL, kind != NULL, ctx ? ctx->context_flags : 0,
        m->diagram_config && m->diagram_config->diagram_type == AV_DIAGRAMTYPE_ENTITYRELATIONSHIP,
        &depth, &style, &pending));
    m->indent_level = depth;
    v->current_is_textblock = style == 1;
    v->current_is_stadium = style == 2;
    v->subgraph_start_incomplete = pending;
}

static void mermaid_print_section_footer(AVTextFormatContext *out)
{
    MermaidContext *m = out->priv;
    const AVTextFormatSection *s = tf_get_section(out, out->level);
    const struct section_data *v;
    uint64_t depth;
    if (!s) return;
    v = ff_vive_mermaid_level(out);
    av_assert0(vive_ffprobe_mermaid_closing(MM_ADDRESS(out), MM_ADDRESS(&m->link_buf),
        MM_VIEW(s->name), MM_VIEW(v->section_id), MM_VIEW(v->src_id), MM_VIEW(v->dest_id),
        MM_VIEW(v->section_type), MM_VIEW(out->section_pbuf[out->level].str), out->level, s->flags,
        ff_vive_mermaid_presence(v), v->current_is_textblock ? 1 : v->current_is_stadium ? 2 : 0,
        v->subgraph_start_incomplete, m->indent_level,
        m->diagram_config && m->diagram_config->diagram_type == AV_DIAGRAMTYPE_ENTITYRELATIONSHIP,
        v->link_type, m->enable_link_colors, m->nb_link_captions[out->level], &depth));
    m->indent_level = depth;
    if (!out->level)
        ff_vive_mermaid_document(out, 0);
}

static void mermaid_print_value(AVTextFormatContext *out, const char *key, const char *text,
                                int64_t number, const int is_int)
{
    MermaidContext *m = out->priv;
    const AVTextFormatSection *s = tf_get_section(out, out->level);
    const struct section_data *v;
    AVBPrint *buffer;
    uint8_t tmp[32];
    uint64_t added;
    unsigned keys;
    if (!s) return;
    v = ff_vive_mermaid_level(out);
    buffer = &out->section_pbuf[out->level];
    keys = !!s->id_key | (!!s->src_id_key << 1) | (!!s->dest_id_key << 2) | (!!s->linktype_key << 3);
    av_assert0(vive_ffprobe_mermaid_field(MM_ADDRESS(out), tmp, sizeof(tmp), MM_ADDRESS(buffer),
        MM_VIEW(key), MM_VIEW(text), MM_VIEW(s->id_key), MM_VIEW(s->src_id_key),
        MM_VIEW(s->dest_id_key), MM_VIEW(s->linktype_key), MM_VIEW(v->section_id),
        MM_VIEW(v->src_id), MM_VIEW(v->dest_id), keys, ff_vive_mermaid_presence(v), s->flags,
        v->subgraph_start_incomplete, m->indent_level,
        m->diagram_config && m->diagram_config->diagram_type == AV_DIAGRAMTYPE_ENTITYRELATIONSHIP,
        is_int, number, buffer->len != 0, &added));
    m->nb_link_captions[out->level] += added;
}
#undef MM_ADDRESS
#undef MM_VIEW
#endif
