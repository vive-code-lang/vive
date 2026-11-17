/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFTOOLS_VIVE_FORMAT_CONTEXT_ADAPTER_H
#define FFTOOLS_VIVE_FORMAT_CONTEXT_ADAPTER_H
#include "format_context_api.h"

static const AVClass textwriter_class;

/* The two public context types have independent layouts. Only the typed
 * pointers cross this boundary; Surface owns the order of their lifetimes. */
typedef struct FFViveFormatContext {
    int writer_only;
    AVTextFormatContext *text, **text_out;
    AVTextWriterContext *writer, **writer_out;
    const AVTextFormatter *formatter;
    const AVTextWriter *driver;
    const AVTextFormatSection *sections;
    int nb_sections;
    AVTextFormatOptions options;
    const char *args, *algorithm;
    AVDictionary *dict;
} FFViveFormatContext;

static FFViveFormatContext *ff_context(uint64_t io) { return (FFViveFormatContext *)(uintptr_t)io; }
static void **ff_context_private(FFViveFormatContext *p)
{ return p->writer_only ? &p->writer->priv : &p->text->priv; }

bool ff_vive_format_prefix(uint64_t table, uint64_t i, uint64_t spelling, uint64_t *matched, uint64_t *following)
{
    const AVTextFormatter *d = ((const AVTextFormatter *const *)(uintptr_t)table)[i];
    const char *end = NULL;
    *matched = av_strstart((const char *)(uintptr_t)spelling,d->name,&end) ? (uintptr_t)d : 0;
    *following = end ? (uint8_t)*end : 0;
    return true;
}
bool ff_vive_format_allocate(uint64_t io, uint64_t *ok)
{
    FFViveFormatContext *p = ff_context(io);
    if (p->writer_only) *ok = (p->writer = av_mallocz(sizeof(*p->writer))) != NULL;
    else                *ok = (p->text = av_mallocz(sizeof(*p->text))) != NULL;
    return true;
}
bool ff_vive_format_private_storage(uint64_t io, uint64_t *ok)
{
    FFViveFormatContext *p = ff_context(io);
    int n = p->writer_only ? p->driver->priv_size : p->formatter->priv_size;
    *ok = (*ff_context_private(p) = av_mallocz(n)) != NULL;
    return true;
}
bool ff_vive_format_requested(uint64_t io, uint64_t *size, uint64_t *opts, uint64_t *init)
{
    FFViveFormatContext *p = ff_context(io);
    if (p->writer_only) {
        *size=p->driver->priv_size; *opts=p->driver->priv_class!=NULL; *init=p->driver->init!=NULL;
    } else {
        *size=p->formatter->priv_size; *opts=p->formatter->priv_class!=NULL; *init=p->formatter->init!=NULL;
    }
    return true;
}
bool ff_vive_format_owned(uint64_t io, uint64_t *live, uint64_t *uninit, uint64_t *opts)
{
    FFViveFormatContext *p = ff_context(io);
    if (p->writer_only) {
        const AVTextWriter *d = p->writer ? p->writer->writer : NULL;
        *live=p->writer!=NULL; *uninit=d && d->uninit; *opts=d && d->priv_class;
    } else {
        const AVTextFormatter *d = p->text ? p->text->formatter : NULL;
        *live=p->text!=NULL; *uninit=d && d->uninit; *opts=d && d->priv_class;
    }
    return true;
}
bool ff_vive_format_buffer_init(uint64_t io, uint64_t i)
{ av_bprint_init(&ff_context(io)->text->section_pbuf[i],1,AV_BPRINT_SIZE_UNLIMITED); return true; }
bool ff_vive_format_buffer_done(uint64_t io, uint64_t i)
{ av_bprint_finalize(&ff_context(io)->text->section_pbuf[i],NULL); return true; }
bool ff_vive_format_defaults(uint64_t io)
{
    AVTextFormatContext *t=ff_context(io)->text;
    t->class=&textcontext_class; av_opt_set_defaults(t); return true;
}
bool ff_vive_format_options(uint64_t io)
{ FFViveFormatContext *p=ff_context(io); p->text->opts=p->options; return true; }
bool ff_vive_format_bind(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io); AVTextFormatContext *t=p->text;
    t->formatter=p->formatter; t->level=-1; t->sections=p->sections;
    t->nb_sections=p->nb_sections; t->writer=p->writer;
    return true;
}
bool ff_vive_format_bind_writer(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io);
    p->writer->class=&textwriter_class; p->writer->writer=p->driver; return true;
}
bool ff_vive_format_writer_defaults(uint64_t io)
{ av_opt_set_defaults(ff_context(io)->writer); return true; }
bool ff_vive_format_private_defaults(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io); void *priv=*ff_context_private(p);
    *(const AVClass **)priv=p->writer_only ? p->driver->priv_class : p->formatter->priv_class;
    av_opt_set_defaults(priv); return true;
}
bool ff_vive_format_init(uint64_t io, uint64_t *rc)
{
    FFViveFormatContext *p=ff_context(io);
    *rc=(int64_t)(p->writer_only ? p->driver->init(p->writer) : p->formatter->init(p->text));
    return true;
}
bool ff_vive_format_uninit(uint64_t io, uint64_t *rc)
{
    FFViveFormatContext *p=ff_context(io);
    *rc=(int64_t)(p->writer_only ? p->writer->writer->uninit(p->writer) : p->text->formatter->uninit(p->text));
    return true;
}
bool ff_vive_format_hash_free(uint64_t io) { av_hash_freep(&ff_context(io)->text->hash); return true; }
bool ff_vive_format_free_private_options(uint64_t io) { av_opt_free(*ff_context_private(ff_context(io))); return true; }
bool ff_vive_format_free_private(uint64_t io) { av_freep(ff_context_private(ff_context(io))); return true; }
bool ff_vive_format_free_options(uint64_t io) { av_opt_free(ff_context(io)->text); return true; }
bool ff_vive_format_free(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io);
    if (p->writer_only) av_freep(&p->writer); else av_freep(&p->text);
    return true;
}
bool ff_vive_format_publish(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io);
    if (p->writer_only) *p->writer_out=p->writer; else *p->text_out=p->text;
    return true;
}
bool ff_vive_format_excessive_sections(uint64_t io, uint64_t maximum)
{
    FFViveFormatContext *p=ff_context(io);
    av_log(p->text,AV_LOG_ERROR,"The number of section definitions (%d) is larger than the maximum allowed (%d)\n",
           p->nb_sections,(int)maximum);
    return true;
}
bool ff_vive_format_parse(uint64_t io, uint64_t *rc)
{
    FFViveFormatContext *p=ff_context(io);
    *rc=(int64_t)av_dict_parse_string(&p->dict,p->args,"=",":",0); return true;
}
bool ff_vive_format_malformed(uint64_t io)
{
    FFViveFormatContext *p=ff_context(io);
    av_log(p->text,AV_LOG_ERROR,"Failed to parse option string '%s' provided to textformat context\n",p->args); return true;
}
bool ff_vive_format_next_option(uint64_t io, uint64_t prev, uint64_t *next)
{
    *next=(uintptr_t)av_dict_iterate(ff_context(io)->dict,(const AVDictionaryEntry *)(uintptr_t)prev); return true;
}
bool ff_vive_format_set_option(uint64_t io, uint64_t entry, uint64_t *rc)
{
    const AVDictionaryEntry *e=(const AVDictionaryEntry *)(uintptr_t)entry;
    *rc=(int64_t)av_opt_set(ff_context(io)->text,e->key,e->value,AV_OPT_SEARCH_CHILDREN); return true;
}
bool ff_vive_format_invalid_option(uint64_t io, uint64_t entry)
{
    const AVDictionaryEntry *e=(const AVDictionaryEntry *)(uintptr_t)entry;
    av_log(ff_context(io)->text,AV_LOG_ERROR,"Failed to set option '%s' with value '%s' provided to textformat context\n",e->key,e->value);
    return true;
}
bool ff_vive_format_free_dictionary(uint64_t io) { av_dict_free(&ff_context(io)->dict); return true; }
bool ff_vive_format_allocate_hash(uint64_t io, uint64_t *rc)
{ FFViveFormatContext *p=ff_context(io); *rc=(int64_t)av_hash_alloc(&p->text->hash,p->algorithm); return true; }
bool ff_vive_format_unknown_hash(uint64_t io)
{ av_log(NULL,AV_LOG_ERROR,"Unknown hash algorithm '%s'\nKnown algorithms:",ff_context(io)->algorithm); return true; }
bool ff_vive_format_hash_name(uint64_t index, uint64_t *name) { *name=(uintptr_t)av_hash_names(index); return true; }
bool ff_vive_format_list_hash(uint64_t name) { av_log(NULL,AV_LOG_ERROR," %s",(const char *)(uintptr_t)name); return true; }
bool ff_vive_format_finish_list(void) { av_log(NULL,AV_LOG_ERROR,"\n"); return true; }
bool ff_vive_format_validate(uint64_t io, uint64_t *rc)
{
    AVTextFormatContext *t=ff_context(io)->text; uint64_t changed;
    *rc=(int64_t)ff_vive_text_utf8(t,t->string_validation_replacement,1,NULL,&changed);
    return true;
}
#endif
