/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

bool vmo_meta_byte(uint64_t s, uint64_t i, uint64_t *value)
{
    *value = ((const unsigned char *)(uintptr_t)s)[i];
    return true;
}

bool vmo_meta_set_kind(uint64_t address, uint64_t value)
{
    *(char *)(uintptr_t)address = value;
    return true;
}

bool vmo_meta_set_value(uint64_t address, uint64_t value)
{
    *(int *)(uintptr_t)address = (int)value;
    return true;
}

bool vmo_meta_set_spec(uint64_t address, uint64_t s, uint64_t offset)
{
    *(const char **)(uintptr_t)address = offset ? (const char *)(uintptr_t)s + offset : "";
    return true;
}

bool vmo_meta_parse_int(uint64_t s, uint64_t offset, uint64_t *value)
{
    *value = (int)strtol((const char *)(uintptr_t)s + offset,NULL,0);
    return true;
}

bool vmo_meta_parse(uint64_t log, uint64_t spec, uint64_t *code, uint64_t *kind, uint64_t *idx, uint64_t *stream)
{
    int i = 0;
    char t = 0;
    const char *s = NULL;
    *code = parse_meta_type((void *)(uintptr_t)log,(const char *)(uintptr_t)spec,&t,&i,&s);
    *kind = t;
    *idx = i;
    *stream = (uintptr_t)s;
    return true;
}

bool vmo_meta_option_count(uint64_t opts, uint64_t which, uint64_t *size)
{
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)opts;
    switch (which) {
    case 0: *size = o->metadata.nb_opt; break;
    case 1: *size = o->metadata_map.nb_opt; break;
    default: *size = o->program.nb_opt;
    }
    return true;
}

bool vmo_meta_option(uint64_t opts, uint64_t which, uint64_t i, uint64_t *arg, uint64_t *spec)
{
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)opts;
    const SpecifierOpt *e = which == 0 ? &o->metadata.opt[i] : which == 1 ? &o->metadata_map.opt[i] : &o->program.opt[i];
    *arg = (uintptr_t)e->u.str;
    *spec = (uintptr_t)e->specifier;
    return true;
}

bool vmo_meta_split_value(uint64_t s, uint64_t *value)
{
    char *v = strchr((char *)(uintptr_t)s,'=');
    if (v) *v++ = 0;
    *value = (uintptr_t)v;
    return true;
}

bool vmo_meta_count(uint64_t ctx, uint64_t kind, uint64_t *size)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)ctx;
    switch (kind) {
    case 's': *size = c->nb_streams; break;
    case 'c': *size = c->nb_chapters; break;
    case 'p': *size = c->nb_programs; break;
    default: av_assert0(0);
    }
    return true;
}

bool vmo_meta_dict(uint64_t ctx, uint64_t kind, uint64_t index, uint64_t *dict)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)ctx;
    switch (kind) {
    case 'g': *dict = (uintptr_t)&c->metadata; break;
    case 's': *dict = (uintptr_t)&c->streams[index]->metadata; break;
    case 'c': *dict = (uintptr_t)&c->chapters[index]->metadata; break;
    case 'p': *dict = (uintptr_t)&c->programs[index]->metadata; break;
    default: av_assert0(0);
    }
    return true;
}

bool vmo_meta_set_string(uint64_t dict, uint64_t key, uint64_t value)
{
    const char *v = (const char *)(uintptr_t)value;
    av_dict_set((AVDictionary **)(uintptr_t)dict,(const char *)(uintptr_t)key,*v ? v : NULL,0);
    return true;
}

bool vmo_meta_match_stream(uint64_t ctx, uint64_t i, uint64_t spec, uint64_t *code)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)ctx;
    *code = check_stream_specifier(c,c->streams[i],(const char *)(uintptr_t)spec);
    return true;
}

bool vmo_meta_fc(uint64_t mux, uint64_t *ctx)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *ctx = (uintptr_t)m->fc;
    return true;
}

bool vmo_meta_copy_dict(uint64_t dst, uint64_t src)
{
    av_dict_copy((AVDictionary **)(uintptr_t)dst,*(AVDictionary **)(uintptr_t)src,AV_DICT_DONT_OVERWRITE);
    return true;
}

bool vmo_meta_chapter_space(uint64_t ifile, uint64_t ctx, uint64_t *ok, uint64_t *size)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)ctx;
    AVFormatContext *in = ((InputFile *)(uintptr_t)ifile)->ctx;
    AVChapter **tmp = av_realloc_f(c->chapters,in->nb_chapters + c->nb_chapters,sizeof(*tmp));
    if (tmp) c->chapters = tmp;
    *ok = !!tmp;
    *size = in->nb_chapters;
    return true;
}

bool vmo_meta_chapter_times(uint64_t ifile, uint64_t ofile, uint64_t i, uint64_t *chapter, uint64_t *start, uint64_t *end, uint64_t *from, uint64_t *length, uint64_t *offset)
{
    InputFile *in = (InputFile *)(uintptr_t)ifile;
    OutputFile *out = (OutputFile *)(uintptr_t)ofile;
    AVChapter *c = in->ctx->chapters[i];
    *chapter = (uintptr_t)c;
    *start = c->start; *end = c->end;
    *from = out->start_time; *length = out->recording_time; *offset = in->ts_offset;
    return true;
}

bool vmo_meta_rescale(uint64_t chapter, uint64_t value, uint64_t *ts)
{
    *ts = av_rescale_q((int64_t)value, AV_TIME_BASE_Q, ((AVChapter *)(uintptr_t)chapter)->time_base);
    return true;
}

bool vmo_meta_new_chapter(uint64_t chapter, uint64_t start, uint64_t end, uint64_t *out)
{
    AVChapter *c = (AVChapter *)(uintptr_t)chapter;
    AVChapter *v = av_mallocz(sizeof(*v));
    if (v) {
        v->id = c->id;
        v->time_base = c->time_base;
        v->start = (int64_t)start;
        v->end = (int64_t)end;
    }
    *out = (uintptr_t)v;
    return true;
}

bool vmo_meta_copy_chapter_dict(uint64_t dst, uint64_t src)
{
    av_dict_copy(&((AVChapter *)(uintptr_t)dst)->metadata,((AVChapter *)(uintptr_t)src)->metadata,0);
    return true;
}

bool vmo_meta_append_chapter(uint64_t ctx, uint64_t chapter)
{
    AVFormatContext *c = (AVFormatContext *)(uintptr_t)ctx;
    c->chapters[c->nb_chapters++] = (AVChapter *)(uintptr_t)chapter;
    return true;
}

bool vmo_meta_file_count(uint64_t *n)
{
    *n = nb_input_files;
    return true;
}

bool vmo_meta_file_context(uint64_t i, uint64_t *ctx)
{
    *ctx = (uintptr_t)input_files[i]->ctx;
    return true;
}

bool vmo_meta_mapped_file(uint64_t s, uint64_t *file, uint64_t *spec)
{
    char *p;
    *file = (int)strtol((const char *)(uintptr_t)s,&p,0);
    *spec = (uintptr_t)(*p ? p + 1 : p);
    return true;
}

bool vmo_meta_copy_one(uint64_t mux, uint64_t ctx, uint64_t outspec, uint64_t inspec, uint64_t flags, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    int *f = (int *)(uintptr_t)flags;
    *code = copy_metadata(m,(AVFormatContext *)(uintptr_t)ctx,(const char *)(uintptr_t)outspec,
                          (const char *)(uintptr_t)inspec,&f[0],&f[1],&f[2]);
    return true;
}

bool vmo_meta_copy_flags(uint64_t flags, uint64_t *global, uint64_t *streams, uint64_t *chapters)
{
    int *f = (int *)(uintptr_t)flags;
    *global = f[0]; *streams = f[1]; *chapters = f[2];
    return true;
}

bool vmo_meta_chapter_source(uint64_t opts, uint64_t *i)
{
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)opts;
    *i = o->chapters_input_file;
    return true;
}

bool vmo_meta_copy_chapters(uint64_t mux, uint64_t i, uint64_t flag)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    copy_chapters(input_files[i], &m->of, m->fc, flag);
    return true;
}

bool vmo_meta_global_defaults(uint64_t mux, uint64_t *duration)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    av_dict_copy(&m->fc->metadata,input_files[0]->ctx->metadata,AV_DICT_DONT_OVERWRITE);
    *duration = m->of.recording_time;
    return true;
}

bool vmo_meta_remove_global(uint64_t mux, uint64_t which)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    static const char *const keys[] = {"duration","creation_time","company_name","product_name","product_version"};
    av_dict_set(&m->fc->metadata,keys[which],NULL,0);
    return true;
}

bool vmo_meta_out_count(uint64_t mux, uint64_t *n)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *n = m->of.nb_streams;
    return true;
}

bool vmo_meta_stream_source(uint64_t mux, uint64_t i, uint64_t *dst, uint64_t *src)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    OutputStream *s = m->of.streams[i];
    *dst = (uintptr_t)&s->st->metadata;
    *src = s->ist ? (uintptr_t)&s->ist->st->metadata : 0;
    return true;
}

bool vmo_meta_disp_alloc(uint64_t n, uint64_t *address)
{
    *address = (uintptr_t)av_calloc(n,sizeof(const char *));
    return true;
}

bool vmo_meta_disp_first(uint64_t mux, uint64_t opts, uint64_t list, uint64_t i, uint64_t *type, uint64_t *manual, uint64_t *source)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    const OptionsContext *o = (const OptionsContext *)(uintptr_t)opts;
    OutputStream *s = m->of.streams[i];
    const char **values = (const char **)(uintptr_t)list;
    opt_match_per_stream_str(s,&o->disposition,m->fc,s->st,&values[i]);
    *type = s->type + 1;
    *manual = !!values[i];
    *source = (uintptr_t)s->ist;
    return true;
}

bool vmo_meta_disp_copy(uint64_t mux, uint64_t i, uint64_t *already)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    OutputStream *s = m->of.streams[i];
    s->st->disposition = s->ist->st->disposition;
    *already = !!(s->st->disposition & AV_DISPOSITION_DEFAULT);
    return true;
}

bool vmo_meta_increment(uint64_t list, uint64_t i)
{
    ((int *)(uintptr_t)list)[i]++;
    return true;
}

bool vmo_meta_mark(uint64_t list, uint64_t i)
{
    ((int *)(uintptr_t)list)[i] = 1;
    return true;
}

bool vmo_meta_disp_value(uint64_t list, uint64_t i, uint64_t *s)
{
    *s = (uintptr_t)((const char **)(uintptr_t)list)[i];
    return true;
}

bool vmo_meta_disp_set(uint64_t mux, uint64_t i, uint64_t s, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *code = av_opt_set(m->of.streams[i]->st,"disposition",(const char *)(uintptr_t)s,0);
    return true;
}

bool vmo_meta_disp_default(uint64_t mux, uint64_t i, uint64_t counts, uint64_t defaults, uint64_t *type, uint64_t *count, uint64_t *already, uint64_t *pic)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    OutputStream *s = m->of.streams[i];
    *type = s->type + 1;
    *count = ((int *)(uintptr_t)counts)[*type];
    *already = ((int *)(uintptr_t)defaults)[*type];
    *pic = !!(s->st->disposition & AV_DISPOSITION_ATTACHED_PIC);
    return true;
}

bool vmo_meta_set_default(uint64_t mux, uint64_t i)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    m->of.streams[i]->st->disposition |= AV_DISPOSITION_DEFAULT;
    return true;
}

bool vmo_meta_free_ptr(uint64_t s)
{
    av_free((void *)(uintptr_t)s);
    return true;
}

bool vmo_meta_program_dict(uint64_t s, uint64_t *code, uint64_t *dict)
{
    AVDictionary *d = NULL;
    *code = av_dict_parse_string(&d,(const char *)(uintptr_t)s,"=",":",AV_DICT_MULTIKEY);
    *dict = (uintptr_t)d;
    return true;
}

bool vmo_meta_prog_field(uint64_t dict, uint64_t kind, uint64_t prev, uint64_t *entry)
{
    static const char *const keys[] = {"program_num","title","st"};
    *entry = (uintptr_t)av_dict_get((AVDictionary *)(uintptr_t)dict,keys[kind],(const AVDictionaryEntry *)(uintptr_t)prev,0);
    return true;
}

bool vmo_meta_entry_int(uint64_t entry, uint64_t *value)
{
    *value = (int)strtol(((const AVDictionaryEntry *)(uintptr_t)entry)->value,NULL,0);
    return true;
}

bool vmo_meta_remove_entry(uint64_t dict, uint64_t entry, uint64_t *updated)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    av_dict_set(&d,((const AVDictionaryEntry *)(uintptr_t)entry)->key,NULL,0);
    *updated = (uintptr_t)d;
    return true;
}

bool vmo_meta_new_program(uint64_t mux, uint64_t id, uint64_t *prog)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *prog = (uintptr_t)av_new_program(m->fc,(int)id);
    return true;
}

bool vmo_meta_program_title(uint64_t prog, uint64_t e)
{
    const AVDictionaryEntry *p = (const AVDictionaryEntry *)(uintptr_t)e;
    av_dict_set(&((AVProgram *)(uintptr_t)prog)->metadata,p->key,p->value,0);
    return true;
}

bool vmo_meta_add_prog_stream(uint64_t mux, uint64_t id, uint64_t n)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    av_program_add_stream_index(m->fc,(int)id,(int)n);
    return true;
}

bool vmo_meta_dict_next(uint64_t dict, uint64_t prev, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate((AVDictionary *)(uintptr_t)dict,(const AVDictionaryEntry *)(uintptr_t)prev);
    return true;
}

bool vmo_meta_stream_key(uint64_t entry, uint64_t *match)
{
    *match = !strcmp(((const AVDictionaryEntry *)(uintptr_t)entry)->key,"st");
    return true;
}

bool vmo_meta_free_dict(uint64_t dict)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    av_dict_free(&d);
    return true;
}

bool vmo_meta_diagnostic(uint64_t log, uint64_t event, uint64_t a, uint64_t b)
{
    void *ctx = (void *)(uintptr_t)log;
    switch (event) {
    case 0: av_log(ctx,AV_LOG_FATAL,"Invalid metadata specifier %s.\n",(const char *)(uintptr_t)a); break;
    case 1: av_log(ctx,AV_LOG_FATAL,"Invalid metadata type %c.\n",(char)a); break;
    case 2: av_log(ctx,AV_LOG_FATAL,"No '=' character in metadata string %s.\n",(const char *)(uintptr_t)a); break;
    case 3: av_log(ctx,AV_LOG_FATAL,"Invalid %s index %d in metadata specifier.\n", a == 'c' ? "chapter" : "program",(int)b); break;
    case 4: av_log(ctx,AV_LOG_FATAL,"Invalid %s index %d while processing metadata maps.\n", a == 'c' ? "chapter" : "program",(int)b); break;
    case 5: av_log(ctx,AV_LOG_FATAL,"Stream specifier %s does not match  any streams.\n",(const char *)(uintptr_t)a); break;
    case 6: av_log(ctx,AV_LOG_FATAL,"Invalid input file index %d while processing metadata maps\n",(int)a); break;
    case 7: av_log(ctx,AV_LOG_FATAL,"Invalid input file index %d in chapter mapping.\n",(int)a); break;
    case 8: av_log(ctx,AV_LOG_ERROR,"Error parsing program specification %s\n",(const char *)(uintptr_t)a); break;
    case 9: av_log(ctx,AV_LOG_FATAL,"Unknown program key %s.\n",((const AVDictionaryEntry *)(uintptr_t)a)->key); break;
    }
    return true;
}
