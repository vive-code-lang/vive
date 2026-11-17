/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked output setup. */

bool vmo_iamf_param_pair(uint64_t group, uint64_t *element, uint64_t *demix, uint64_t *recon)
{
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    AVIAMFAudioElement *e = g->params.iamf_audio_element;
    e->demixing_info = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_DEMIXING,1,NULL);
    e->recon_gain_info = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_RECON_GAIN,1,NULL);
    *element = (uintptr_t)e;
    *demix = (uintptr_t)e->demixing_info;
    *recon = (uintptr_t)e->recon_gain_info;
    return true;
}

bool vmo_iamf_token(uint64_t start, uint64_t cursor, uint64_t inner, uint64_t *part, uint64_t *next)
{
    char *p = (char *)(uintptr_t)cursor;
    *part = (uintptr_t)av_strtok((char *)(uintptr_t)start,inner ? "|" : ",",&p);
    *next = (uintptr_t)p;
    return true;
}

bool vmo_iamf_trim(uint64_t cursor, uint64_t *next)
{
    char *p = (char *)(uintptr_t)cursor;
    *next = (uintptr_t)(p + strspn(p," \n\t\r"));
    return true;
}

bool vmo_iamf_prefix(uint64_t s, uint64_t k, uint64_t *matched, uint64_t *tail)
{
    static const char *const keys[] = {"layer=","demixing=","recon_gain=","submix=","element=","layout="};
    const char *text = (const char *)(uintptr_t)s;
    *matched = av_strstart(text,keys[k],&text);
    *tail = (uintptr_t)text;
    return true;
}

bool vmo_iamf_parse_dict(uint64_t s, uint64_t *code, uint64_t *dict)
{
    AVDictionary *d = NULL;
    *code = av_dict_parse_string(&d,(const char *)(uintptr_t)s,"=",":",0);
    *dict = (uintptr_t)d;
    return true;
}

bool vmo_iamf_free_dict(uint64_t dict)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    av_dict_free(&d);
    return true;
}

bool vmo_iamf_set_opts(uint64_t obj, uint64_t dict, uint64_t children, uint64_t *rest)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    if (children) av_opt_set_dict2((void *)(uintptr_t)obj,&d,AV_OPT_SEARCH_CHILDREN);
    else av_opt_set_dict((void *)(uintptr_t)obj,&d);
    *rest = (uintptr_t)d;
    return true;
}

bool vmo_iamf_first(uint64_t dict, uint64_t *e)
{
    *e = (uintptr_t)av_dict_iterate((AVDictionary *)(uintptr_t)dict,NULL);
    return true;
}

bool vmo_iamf_layer(uint64_t e, uint64_t *item)
{
    *item = (uintptr_t)av_iamf_audio_element_add_layer((AVIAMFAudioElement *)(uintptr_t)e);
    return true;
}

bool vmo_iamf_block(uint64_t param, uint64_t *item)
{
    *item = (uintptr_t)av_iamf_param_definition_get_subblock((AVIAMFParamDefinition *)(uintptr_t)param,0);
    return true;
}

bool vmo_iamf_layers(uint64_t e, uint64_t *n)
{
    *n = ((AVIAMFAudioElement *)(uintptr_t)e)->nb_layers;
    return true;
}

bool vmo_iamf_dup(uint64_t s, uint64_t *copy)
{
    *copy = (uintptr_t)av_strdup((const char *)(uintptr_t)s);
    return true;
}

bool vmo_iamf_free_ptr(uint64_t s)
{
    av_free((void *)(uintptr_t)s);
    return true;
}

bool vmo_iamf_new_mix(uint64_t group, uint64_t *mix)
{
    *mix = (uintptr_t)av_iamf_mix_presentation_add_submix(((AVStreamGroup *)(uintptr_t)group)->params.iamf_mix_presentation);
    return true;
}

bool vmo_iamf_mix_param(uint64_t mix, uint64_t *ok)
{
    AVIAMFSubmix *m = (AVIAMFSubmix *)(uintptr_t)mix;
    *ok = (uintptr_t)(m->output_mix_config = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN,0,NULL));
    return true;
}

bool vmo_iamf_index(uint64_t dict, uint64_t *index, uint64_t *valid)
{
    const AVDictionaryEntry *e = av_dict_get((AVDictionary *)(uintptr_t)dict,"stg",NULL,0);
    char *p = NULL;
    *index = e ? strtoll(e->value,&p,0) : -1;
    *valid = p && !*p;
    return true;
}

bool vmo_iamf_group_count(uint64_t mux, uint64_t *n)
{
    *n = ((Muxer *)(uintptr_t)mux)->fc->nb_stream_groups;
    return true;
}

bool vmo_iamf_is_audio(uint64_t mux, uint64_t idx, uint64_t *yes)
{
    *yes = ((Muxer *)(uintptr_t)mux)->fc->stream_groups[idx]->type == AV_STREAM_GROUP_PARAMS_IAMF_AUDIO_ELEMENT;
    return true;
}

bool vmo_iamf_element(uint64_t mix, uint64_t *item)
{
    *item = (uintptr_t)av_iamf_submix_add_element((AVIAMFSubmix *)(uintptr_t)mix);
    return true;
}

bool vmo_iamf_element_config(uint64_t item, uint64_t mux, uint64_t idx, uint64_t *ok)
{
    AVIAMFSubmixElement *e = (AVIAMFSubmixElement *)(uintptr_t)item;
    e->audio_element_id = ((Muxer *)(uintptr_t)mux)->fc->stream_groups[idx]->id;
    *ok = (uintptr_t)(e->element_mix_config = av_iamf_param_definition_alloc(AV_IAMF_PARAMETER_DEFINITION_MIX_GAIN,0,NULL));
    return true;
}

bool vmo_iamf_remove_stg(uint64_t dict, uint64_t *next)
{
    AVDictionary *d = (AVDictionary *)(uintptr_t)dict;
    av_dict_set(&d,"stg",NULL,0);
    *next = (uintptr_t)d;
    return true;
}

bool vmo_iamf_layout(uint64_t mix, uint64_t *item)
{
    *item = (uintptr_t)av_iamf_submix_add_layout((AVIAMFSubmix *)(uintptr_t)mix);
    return true;
}

bool vmo_iamf_elements(uint64_t mix, uint64_t *n)
{
    *n = ((AVIAMFSubmix *)(uintptr_t)mix)->nb_elements;
    return true;
}

bool vmo_iamf_notice(uint64_t mux, uint64_t group, uint64_t event, uint64_t arg)
{
    Muxer *m = (Muxer *)(uintptr_t)mux;
    AVStreamGroup *g = (AVStreamGroup *)(uintptr_t)group;
    const char *s = (const char *)(uintptr_t)arg;
    const AVDictionaryEntry *e = (const AVDictionaryEntry *)(uintptr_t)arg;
    switch(event) {
    case 0: av_log(m,AV_LOG_ERROR,"Error parsing audio element specification %s\n",s); break;
    case 1: av_log(m,AV_LOG_ERROR,"Error adding layer to stream group %d\n",g->index); break;
    case 2: av_log(m,AV_LOG_FATAL,"Unknown layer key %s.\n",e->key); break;
    case 3: av_log(m,AV_LOG_ERROR,"No layer in audio element specification\n"); break;
    case 4: av_log(m,AV_LOG_ERROR,"No submix in mix presentation specification \"%s\"\n",s); break;
    case 5: av_log(m,AV_LOG_ERROR,"Error adding submix to stream group %d\n",g->index); break;
    case 6: av_log(m,AV_LOG_ERROR,"Error parsing submix specification \"%s\"\n",s); break;
    case 7: av_log(m,AV_LOG_ERROR,"Invalid or missing stream group index in submix element specification \"%s\"\n",s); break;
    case 8: av_log(m,AV_LOG_ERROR,"Error adding element to submix\n"); break;
    case 9: av_log(m,AV_LOG_ERROR,"Error adding layout to submix\n"); break;
    case 10: av_log(m,AV_LOG_FATAL,"Unknown submix key %s.\n",e->key); break;
    case 11: av_log(m,AV_LOG_ERROR,"No audio elements in submix specification \"%s\"\n",s); break;
    }
    return true;
}
