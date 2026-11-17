/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_TEXT_CORE_ADAPTER_H
#define VIVE_FFPROBE_TEXT_CORE_ADAPTER_H
#include "text_core_api.h"

static inline AVTextFormatContext *ff_vive_text_context(uint64_t out)
{ return (AVTextFormatContext *)(uintptr_t)out; }

bool ff_vive_text_bad_section(uint64_t out, uint64_t id)
{ av_log(ff_vive_text_context(out), AV_LOG_ERROR, "Invalid section_id for section_header: %d\n", (int)id); return true; }

bool ff_vive_text_bad_level(uint64_t out, uint64_t level)
{ av_log(ff_vive_text_context(out), AV_LOG_ERROR, "Invalid level for section_footer: %d\n", (int)level); return true; }

bool ff_vive_text_enter(uint64_t out, uint64_t level, uint64_t id)
{
    AVTextFormatContext *t = ff_vive_text_context(out);
    t->level = (int)level;
    av_assert0(t->level < SECTION_MAX_NB_LEVELS);
    t->nb_item[t->level] = 0;
    memset(t->nb_item_type[t->level], 0, sizeof(t->nb_item_type[t->level]));
    t->section[t->level] = &t->sections[id];
    return true;
}

bool ff_vive_text_section_header(uint64_t out, uint64_t data)
{
    AVTextFormatContext *t = ff_vive_text_context(out);
    t->formatter->print_section_header(t, (const void *)(uintptr_t)data);
    return true;
}

bool ff_vive_text_parent(uint64_t out, uint64_t level, uint64_t *id)
{ *id = (int64_t)ff_vive_text_context(out)->section[level-1]->id; return true; }

bool ff_vive_text_finish_parent(uint64_t out, uint64_t level)
{
    AVTextFormatContext *t = ff_vive_text_context(out);
    t->nb_item[level-1]++;
    t->nb_item_type[level-1][t->section[level]->id]++;
    return true;
}

bool ff_vive_text_section_footer(uint64_t out)
{
    AVTextFormatContext *t = ff_vive_text_context(out);
    t->formatter->print_section_footer(t);
    return true;
}

bool ff_vive_text_set_level(uint64_t out, uint64_t level)
{ ff_vive_text_context(out)->level = (int)level; return true; }

typedef struct FFViveTextField {
    AVTextFormatContext *ctx;
    const AVTextFormatSection *section;
    const char *original[2], *render[2];
    char *owned[2];
    int64_t number;
} FFViveTextField;

static FFViveTextField *ff_vive_text_field_ref(uint64_t io) { return (FFViveTextField *)(uintptr_t)io; }

bool ff_vive_text_assert_integer(uint64_t io)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    av_assert0(f->original[0] && f->ctx->level >= 0 && f->ctx->level < SECTION_MAX_NB_LEVELS);
    return true;
}

bool ff_vive_text_selected(uint64_t io, uint64_t *yes)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    *yes = !f->ctx->opts.is_key_selected || f->ctx->opts.is_key_selected(f->ctx, f->original[0]);
    return true;
}

bool ff_vive_text_integer(uint64_t io)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    f->ctx->formatter->print_integer(f->ctx, f->original[0], f->number);
    return true;
}

bool ff_vive_text_string(uint64_t io)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    f->ctx->formatter->print_string(f->ctx, f->render[0], f->render[1]);
    return true;
}

bool ff_vive_text_invalid_pair(uint64_t io)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    av_log(f->ctx, AV_LOG_ERROR, "Invalid key=value string combination %s=%s in section %s\n",
           f->original[0], f->original[1], f->section->unique_name);
    return true;
}

bool ff_vive_text_count_field(uint64_t io)
{
    AVTextFormatContext *t = ff_vive_text_field_ref(io)->ctx;
    t->nb_item[t->level]++;
    return true;
}

typedef struct FFViveUTF8 {
    AVTextFormatContext *ctx;
    const char *src;
    AVBPrint result;
} FFViveUTF8;

bool ff_vive_text_invalid_bytes(uint64_t io, uint8_t *hex, size_t capacity, uint64_t startup)
{
    FFViveUTF8 *v = (FFViveUTF8 *)(uintptr_t)io;
    if (startup)
        av_log(v->ctx, AV_LOG_ERROR, "Invalid UTF8 sequence %s found in string validation replace '%s'\n", hex, v->src);
    else
        av_log(v->ctx, AV_LOG_DEBUG, "Invalid UTF-8 sequence '%s' found in string '%s'\n", hex, v->src);
    return true;
}

bool ff_vive_text_invalid_string(uint64_t io)
{
    FFViveUTF8 *v = (FFViveUTF8 *)(uintptr_t)io;
    av_log(v->ctx, AV_LOG_ERROR, "Invalid UTF-8 sequence found in string '%s'\n", v->src);
    return true;
}

bool ff_vive_text_retained(uint64_t io, uint64_t offset, uint64_t count)
{
    FFViveUTF8 *v = (FFViveUTF8 *)(uintptr_t)io;
    const char *source = v->src + offset;
    while (count > UINT_MAX) {
        av_bprint_append_data(&v->result, source, UINT_MAX);
        source += UINT_MAX; count -= UINT_MAX;
    }
    if (count) av_bprint_append_data(&v->result, source, count);
    return true;
}

bool ff_vive_text_replacement(uint64_t io)
{
    FFViveUTF8 *v = (FFViveUTF8 *)(uintptr_t)io;
    av_bprintf(&v->result, "%s", v->ctx->string_validation_replacement);
    return true;
}

bool ff_vive_text_replaced(uint64_t io, uint64_t invalid)
{
    FFViveUTF8 *v = (FFViveUTF8 *)(uintptr_t)io;
    av_log(v->ctx, AV_LOG_WARNING, "%d invalid UTF-8 sequence(s) found in string '%s', replaced with '%s'\n",
           (int)invalid, v->src, v->ctx->string_validation_replacement);
    return true;
}

static int ff_vive_text_utf8(AVTextFormatContext *t, const char *src, int startup, char **owned, uint64_t *changed)
{
    FFViveUTF8 v = { .ctx = t, .src = src };
    uint8_t hex[16];
    uint64_t refused;
    av_bprint_init(&v.result, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_assert0(vive_ffprobe_text_utf8((uintptr_t)&v, (const uint8_t *)src, strlen(src), hex, sizeof(hex),
                                     t->string_validation, t->string_validation_utf8_flags, startup, changed, &refused));
    av_bprint_finalize(&v.result, *changed ? owned : NULL);
    return !refused ? 0 : startup ? AVERROR(EILSEQ) : AVERROR_INVALIDDATA;
}

bool ff_vive_text_checked_part(uint64_t io, uint64_t part, uint64_t *status)
{
    FFViveTextField *f = ff_vive_text_field_ref(io);
    uint64_t changed;
    *status = (int64_t)ff_vive_text_utf8(f->ctx, f->original[part], 0, &f->owned[part], &changed);
    if (changed) f->render[part] = f->owned[part];
    return true;
}

static inline int ff_vive_text_dispatch(FFViveTextField *f, int integer, int flags)
{
    uint64_t rc;
    av_assert0(vive_ffprobe_text_field((uintptr_t)f, integer, (int64_t)f->ctx->opts.show_optional_fields,
                                      flags, f->ctx->formatter->flags, &rc));
    av_free(f->owned[0]); av_free(f->owned[1]);
    return (int)(int64_t)rc;
}
#endif
