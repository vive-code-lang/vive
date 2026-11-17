/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

bool vmo_group_serialize(uint64_t obj, uint64_t *code, uint64_t *text)
{
    char *s = NULL;
    *code = av_opt_serialize((void *)(uintptr_t)obj,0, AV_OPT_SERIALIZE_SKIP_DEFAULTS | AV_OPT_SERIALIZE_SEARCH_CHILDREN,&s,'=',':');
    *text = (uintptr_t)s;
    return true;
}

bool vmo_group_write(uint64_t bp, uint64_t text, uint64_t *length)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    char *s = (char *)(uintptr_t)text;
    av_bprintf(b,"%s",s);
    *length = (int)strlen(s);
    return true;
}

bool vmo_group_release(uint64_t text)
{
    av_free((void *)(uintptr_t)text);
    return true;
}

bool vmo_group_emit(uint64_t mux, uint64_t obj, uint64_t bp, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    *code = of_serialize_options(m,(void *)(uintptr_t)obj,b);
    return true;
}

bool vmo_group_groups(uint64_t mux, uint64_t *n)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *n = m->fc->nb_stream_groups;
    return true;
}

bool vmo_group_identity(uint64_t mux, uint64_t i, uint64_t *id, uint64_t *index)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVStreamGroup *g = m->fc->stream_groups[i];
    *id = g->id; *index = g->index;
    return true;
}

bool vmo_group_lookup(uint64_t mux, uint64_t id, uint64_t *index)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *index = get_stream_group_index_from_id(m,(int64_t)id);
    return true;
}

bool vmo_group_mapped_file(uint64_t text, uint64_t *file, uint64_t *rest, uint64_t *found)
{
    const char *s = (const char *)(uintptr_t)text;
    char *p;
    *file = (int)strtol(s,&p,0);
    *rest = (uintptr_t)p; *found = p != s;
    return true;
}

bool vmo_group_files(uint64_t *n)
{
    *n = nb_input_files;
    return true;
}

bool vmo_group_mapped_index(uint64_t rest, uint64_t file, uint64_t *index, uint64_t *end, uint64_t *remaining, uint64_t *count)
{
    const char *s = (const char *)(uintptr_t)rest;
    char *p;
    *index = (int)strtol(*s == '=' ? s + 1 : s,&p,0);
    *end = (uintptr_t)p; *remaining = !!*p;
    *count = input_files[file]->ctx->nb_stream_groups;
    return true;
}

bool vmo_group_mapped_group(uint64_t file, uint64_t i, uint64_t *group)
{
    *group = (uintptr_t)input_files[file]->ctx->stream_groups[i];
    return true;
}

bool vmo_group_map_options(uint64_t address, uint64_t bp, uint64_t *code)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    *code = av_dict_parse_string((AVDictionary **)(uintptr_t)address,b->str,"=",":",0);
    return true;
}

bool vmo_group_map_type(uint64_t address, uint64_t group, uint64_t bp, uint64_t *type)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    av_dict_set_int((AVDictionary **)(uintptr_t)address,"type",g->type,0);
    av_bprint_clear(b); *type = g->type;
    return true;
}

bool vmo_group_literal(uint64_t bp, uint64_t k)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    static const char *const strings[] = {",demixing=",",recon_gain=",":",",layer=",",submix=","|element=","|layout="};
    av_bprintf(b,"%s",strings[k]);
    return true;
}

bool vmo_group_number(uint64_t bp, uint64_t index)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)bp;
    av_bprintf(b,"stg=%"PRId64,(int64_t)index);
    return true;
}

bool vmo_group_param(uint64_t group, uint64_t k, uint64_t *obj)
{
    AVIAMFAudioElement *e = ((AVStreamGroup *)(uintptr_t)group)->params.iamf_audio_element;
    *obj = (uintptr_t)(k ? e->recon_gain_info : e->demixing_info);
    return true;
}

bool vmo_group_group_children(uint64_t group, uint64_t kind, uint64_t *n)
{
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    *n = kind ? g->params.iamf_mix_presentation->nb_submixes : g->params.iamf_audio_element->nb_layers;
    return true;
}

bool vmo_group_group_child(uint64_t group, uint64_t kind, uint64_t i, uint64_t *obj)
{
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    *obj = kind ? (uintptr_t)g->params.iamf_mix_presentation->submixes[i] : (uintptr_t)g->params.iamf_audio_element->layers[i];
    return true;
}

bool vmo_group_subblocks(uint64_t obj, uint64_t *n)
{
    *n = ((AVIAMFParamDefinition *)(uintptr_t)obj)->nb_subblocks;
    return true;
}

bool vmo_group_subblock(uint64_t obj, uint64_t i, uint64_t *sub)
{
    *sub = (uintptr_t)av_iamf_param_definition_get_subblock((AVIAMFParamDefinition *)(uintptr_t)obj,i);
    return true;
}

bool vmo_group_mix_children(uint64_t mix, uint64_t *param, uint64_t *ne, uint64_t *nl)
{
    AVIAMFSubmix *s = (AVIAMFSubmix *)(uintptr_t)mix;
    *param = (uintptr_t)s->output_mix_config; *ne = s->nb_elements; *nl = s->nb_layouts;
    return true;
}

bool vmo_group_element(uint64_t mix, uint64_t j, uint64_t *obj, uint64_t *param, uint64_t *id)
{
    AVIAMFSubmixElement *e = ((AVIAMFSubmix *)(uintptr_t)mix)->elements[j];
    *obj = (uintptr_t)e; *param = (uintptr_t)e->element_mix_config; *id = e->audio_element_id;
    return true;
}

bool vmo_group_mix_layout(uint64_t mix, uint64_t j, uint64_t *obj)
{
    *obj = (uintptr_t)((AVIAMFSubmix *)(uintptr_t)mix)->layouts[j];
    return true;
}

bool vmo_group_group_options(uint64_t opts, uint64_t *n)
{
    *n = ((OptionsContext *)(uintptr_t)opts)->stream_groups.nb_opt;
    return true;
}

bool vmo_group_duplicate_option(uint64_t opts, uint64_t i, uint64_t *string)
{
    *string = (uintptr_t)av_strdup(((OptionsContext *)(uintptr_t)opts)->stream_groups.opt[i].u.str);
    return true;
}

bool vmo_group_first_token(uint64_t string, uint64_t *token, uint64_t *rest)
{
    char *ptr = NULL;
    *token = (uintptr_t)av_strtok((char *)(uintptr_t)string,",",&ptr);
    *rest = (uintptr_t)(ptr ? ptr + strspn(ptr," \n\t\r") : NULL);
    return true;
}

bool vmo_group_parse_token(uint64_t mux, uint64_t token, uint64_t rest, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *code = of_parse_group_token(m,(const char *)(uintptr_t)token,(char *)(uintptr_t)rest);
    return true;
}

bool vmo_group_parse_dict(uint64_t token, uint64_t *code, uint64_t *dict)
{
    AVDictionary *d = NULL;
    *code = av_dict_parse_string(&d,(const char *)(uintptr_t)token,"=",":",AV_DICT_MULTIKEY);
    *dict = (uintptr_t)d;
    return true;
}

bool vmo_group_dict_copy(uint64_t dict, uint64_t *tmp)
{
    AVDictionary *d = NULL;
    av_dict_copy(&d,(AVDictionary *)(uintptr_t)dict,0);
    *tmp = (uintptr_t)d;
    return true;
}

bool vmo_group_dict_get(uint64_t dict, uint64_t kind, uint64_t previous, uint64_t *entry)
{
    static const char *const keys[] = {"map","type","st","stg"};
    *entry = (uintptr_t)av_dict_get((AVDictionary *)(uintptr_t)dict,keys[kind],(const AVDictionaryEntry *)(uintptr_t)previous,0);
    return true;
}

bool vmo_group_entry_text(uint64_t entry, uint64_t *text)
{
    *text = (uintptr_t)((const AVDictionaryEntry *)(uintptr_t)entry)->value;
    return true;
}

bool vmo_group_map_spec(uint64_t mux, uint64_t dict, uint64_t entry, uint64_t *code, uint64_t *updated, uint64_t *string)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    AVBPrint bp;
    char *s = NULL;
    av_bprint_init(&bp,0,AV_BPRINT_SIZE_AUTOMATIC);
    *code = of_map_group(m,&d,&bp,((const AVDictionaryEntry *)(uintptr_t)entry)->value);
    av_bprint_finalize(&bp,(int)*code < 0 ? NULL : &s);
    *updated = (uintptr_t)d; *string = (uintptr_t)s;
    return true;
}

bool vmo_group_group_type(uint64_t entry, uint64_t *code, uint64_t *type)
{
    const AVOption opts[] = {
        { "type", "Set group type", offsetof(AVStreamGroup, type), AV_OPT_TYPE_INT,
                { .i64 = 0 }, 0, INT_MAX, AV_OPT_FLAG_ENCODING_PARAM, .unit = "type" },
            { "iamf_audio_element",    NULL, 0, AV_OPT_TYPE_CONST,
                { .i64 = AV_STREAM_GROUP_PARAMS_IAMF_AUDIO_ELEMENT },    .unit = "type" },
            { "iamf_mix_presentation", NULL, 0, AV_OPT_TYPE_CONST,
                { .i64 = AV_STREAM_GROUP_PARAMS_IAMF_MIX_PRESENTATION }, .unit = "type" },
        { NULL },
    };
    const AVClass class = {
        .class_name = "StreamGroupType",
        .item_name  = av_default_item_name,
        .option     = opts,
        .version    = LIBAVUTIL_VERSION_INT,
    };
    const AVClass *pclass = &class;
    int t = 0;
    *code = av_opt_eval_int(&pclass,opts,((const AVDictionaryEntry *)(uintptr_t)entry)->value,&t);
    *type = t;
    return true;
}

bool vmo_group_create(uint64_t mux, uint64_t type, uint64_t tmp, uint64_t *group, uint64_t *updated)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVDictionary *d = (AVDictionary *)(uintptr_t)tmp;
    *group = (uintptr_t)avformat_stream_group_create(m->fc,type,&d);
    *updated = (uintptr_t)d;
    return true;
}

bool vmo_group_stream_count(uint64_t mux, uint64_t *n)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *n = m->fc->nb_streams;
    return true;
}

bool vmo_group_index(uint64_t entry, uint64_t *idx, uint64_t *remains)
{
    char *p;
    *idx = strtoll(((const AVDictionaryEntry *)(uintptr_t)entry)->value,&p,0);
    *remains = !!*p;
    return true;
}

bool vmo_group_add_direct(uint64_t mux, uint64_t group, uint64_t i, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *code = avformat_stream_group_add_stream((AVStreamGroup *)(uintptr_t)group,m->fc->streams[i]);
    return true;
}

bool vmo_group_source_streams(uint64_t mux, uint64_t index, uint64_t *n)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *n = m->fc->stream_groups[index]->nb_streams;
    return true;
}

bool vmo_group_add_indirect(uint64_t mux, uint64_t group, uint64_t index, uint64_t i, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    *code = avformat_stream_group_add_stream((AVStreamGroup *)(uintptr_t)group,m->fc->stream_groups[index]->streams[i]);
    return true;
}

bool vmo_group_details(uint64_t mux, uint64_t group, uint64_t ptr, uint64_t kind, uint64_t *code)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    *code = kind == AV_STREAM_GROUP_PARAMS_IAMF_AUDIO_ELEMENT ?
            of_parse_iamf_audio_element_layers(m,g,(char *)(uintptr_t)ptr) :
            of_parse_iamf_submixes(m,g,(char *)(uintptr_t)ptr);
    return true;
}

bool vmo_group_clear_keys(uint64_t tmp, uint64_t *dict)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)tmp;
    av_dict_set(&d,"map",NULL,0); av_dict_set(&d,"type",NULL,0); *dict = (uintptr_t)d;
    return true;
}

bool vmo_group_next_entry(uint64_t dict, uint64_t previous, uint64_t *entry)
{
    *entry = (uintptr_t)av_dict_iterate((AVDictionary *)(uintptr_t)dict,(const AVDictionaryEntry *)(uintptr_t)previous);
    return true;
}

bool vmo_group_stream_key(uint64_t entry, uint64_t *matches)
{
    const char *key = ((const AVDictionaryEntry *)(uintptr_t)entry)->key;
    *matches = !strcmp(key,"st") || !strcmp(key,"stg");
    return true;
}

bool vmo_group_free_dict(uint64_t dict)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    av_dict_free(&d);
    return true;
}

bool vmo_group_diagnostic(uint64_t mux, uint64_t event, uint64_t value)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    const char *s = (const char *)(uintptr_t)value;
    switch(event) {
    case 0: av_log(m,AV_LOG_ERROR,"Failed to serialize group\n"); break;
    case 1: av_log(m,AV_LOG_ERROR,"Invalid input file index: %d.\n",(int)value); break;
    case 2: av_log(m,AV_LOG_ERROR,"Invalid input stream group index: %d.\n",(int)value); break;
    case 3: av_log(m,AV_LOG_ERROR,"Error parsing mapped group specification %s\n",s); break;
    case 4: av_log(m,AV_LOG_ERROR,"Invalid or missing stream group index in submix element"); break;
    case 5: av_log(m,AV_LOG_ERROR,"Unsupported mapped group type %d.\n",(int)value); break;
    case 6: av_log(m,AV_LOG_ERROR,"Error parsing group specification %s\n",s); break;
    case 7: av_log(m,AV_LOG_ERROR,"Unexpected extra parameters when mapping a stream group\n"); break;
    case 8: av_log(m,AV_LOG_ERROR,"No type specified for Stream Group in \"%s\"\n",s); break;
    case 9: av_log(m,AV_LOG_ERROR,"Invalid group type \"%s\"\n",s); break;
    case 10: av_log(m,AV_LOG_ERROR,"Invalid stream index %"PRId64"\n",(int64_t)value); break;
    case 11: av_log(m,AV_LOG_ERROR,"Invalid stream group index %"PRId64"\n",(int64_t)value); break;
    case 12: av_log(m,AV_LOG_FATAL,"Unknown group type %d.\n",(int)value); break;
    case 13: av_log(m,AV_LOG_FATAL,"Unknown group key %s.\n",((const AVDictionaryEntry *)(uintptr_t)value)->key); break;
    }
    return true;
}
