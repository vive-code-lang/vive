/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_option_match.h"
typedef struct {
    void *logctx;
    const SpecifierOptList *options;
    AVFormatContext *format;
    AVStream *stream;
    AVStreamGroup *group;
    char media;
} FFOptionMatch;
typedef struct {
    void *logctx;
    const char *name;
    const AVCodecDescriptor *descriptor;
    int encoder;
} FFCodecLookup;

bool ffom_test(uint64_t job, uint64_t i, uint64_t *hit)
{
    FFOptionMatch *m = (FFOptionMatch *)(uintptr_t)job;
    const SpecifierOpt *o = &m->options->opt[i];
    if (m->media)
        *hit = o->specifier[0] == m->media && !o->specifier[1];
    else if (m->group)
        *hit = stream_group_specifier_match(&o->stream_spec, m->format, m->group, m->logctx);
    else
        *hit = stream_specifier_match(&o->stream_spec, m->format, m->stream, m->logctx);
    return true;
}

bool ffom_duplicate(uint64_t job, uint64_t index)
{
    FFOptionMatch *m = (FFOptionMatch *)(uintptr_t)job;
    const SpecifierOptList *sol = m->options;
    const SpecifierOpt *so = &sol->opt[index];
    const char *spec = so->specifier && *so->specifier ? so->specifier : "";
    char names[128], buf[32];
    const char *value = buf;
    snprintf(names, sizeof(names), "-%s", sol->opt_canon->name);
    if (sol->opt_canon->flags & OPT_HAS_ALT) {
        const char *const *alt = sol->opt_canon->u1.names_alt;
        for (int i = 0; alt[i]; i++) av_strlcatf(names, sizeof(names), "/-%s", alt[i]);
    }
    switch (sol->type) {
    case OPT_TYPE_STRING: value = so->u.str; break;
    case OPT_TYPE_INT:    snprintf(buf, sizeof(buf), "%d", so->u.i); break;
    case OPT_TYPE_INT64:  snprintf(buf, sizeof(buf), "%"PRId64, so->u.i64); break;
    case OPT_TYPE_FLOAT:  snprintf(buf, sizeof(buf), "%f", so->u.f); break;
    case OPT_TYPE_DOUBLE: snprintf(buf, sizeof(buf), "%f", so->u.dbl); break;
    default: av_assert0(0);
    }
    av_log(m->logctx, AV_LOG_WARNING,
           "Multiple %s options specified for %s %d, only the last option '-%s%s%s %s' will be used.\n",
           names, m->group ? "stream group" : "stream", m->group ? m->group->index : m->stream->index,
           sol->opt_canon->name, *spec ? ":" : "", spec, value);
    return true;
}
bool ffom_named(uint64_t job,uint64_t *codec)
{
    FFCodecLookup *l=(FFCodecLookup *)(uintptr_t)job;
    *codec=(uintptr_t)(l->encoder?avcodec_find_encoder_by_name(l->name):avcodec_find_decoder_by_name(l->name));
    return true;
}
bool ffom_descriptor(uint64_t job,uint64_t *codec)
{
    FFCodecLookup *l=(FFCodecLookup *)(uintptr_t)job;l->descriptor=avcodec_descriptor_get_by_name(l->name);
    *codec=l->descriptor?(uintptr_t)(l->encoder?avcodec_find_encoder(l->descriptor->id):avcodec_find_decoder(l->descriptor->id)):0;
    return true;
}
bool ffom_type(uint64_t codec,uint64_t *kind){*kind=(int64_t)((const AVCodec *)(uintptr_t)codec)->type;return true;}
bool ffom_codec_message(uint64_t job,uint64_t codec,uint64_t what)
{
    FFCodecLookup *l=(FFCodecLookup *)(uintptr_t)job;const char *kind=l->encoder?"encoder":"decoder";
    if(what==0)av_log(l->logctx,AV_LOG_VERBOSE,"Matched %s '%s' for codec '%s'.\n",kind,((const AVCodec *)(uintptr_t)codec)->name,l->descriptor->name);
    else if(what==1)av_log(l->logctx,AV_LOG_FATAL,"Unknown %s '%s'\n",kind,l->name);
    else av_log(l->logctx,AV_LOG_FATAL,"Invalid %s type '%s'\n",kind,l->name);
    return true;
}
bool ffom_unsigned(uint64_t job,uint64_t at,uint64_t *end,uint64_t *value)
{
    const char *s=(const char *)(uintptr_t)job;char *finish;
    *value=(unsigned)strtoul(s+at,&finish,0);*end=(size_t)(finish-s);return true;
}
