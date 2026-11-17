/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_option_values.h"

typedef struct FFCommandOption {
    void *ctx;
    const char *opt, *arg;
    char *text;
    char date[128];
    AVIOContext *progress;
    AVDictionary *saved[2];
} FFCommandOption;

static FFCommandOption *ffov(uint64_t ptr) { return (FFCommandOption *)(uintptr_t)ptr; }

bool ffov_named(uint64_t ptr, uint64_t sink, const uint8_t *key, size_t size, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    OptionsContext *o = j->ctx;
    const char *name = (const char *)key;
    *status = (int64_t)(sink == 1 ? av_dict_set(&o->g->codec_opts, name, j->arg, 0)
                                  : parse_option(o, name, sink == 2 ? j->text : j->arg, options));
    return true;
}

bool ffov_original(uint64_t ptr, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    OptionsContext *o = j->ctx;
    *status = (int64_t)av_dict_set(&o->g->codec_opts, j->opt, j->arg, 0);
    return true;
}

bool ffov_dynamic(uint64_t ptr, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    *status = (int64_t)parse_option(j->ctx, j->text, j->arg, options);
    return true;
}

bool ffov_prepare(uint64_t ptr, uint64_t form, uint64_t *allocated)
{
    FFCommandOption *j = ffov(ptr);
    switch (form) {
    case 0: j->text = av_asprintf("%s:%c", j->opt + 1, *j->opt); break;
    case 1: j->text = av_asprintf("q%s", j->opt + 6); break;
    case 2: j->text = av_asprintf("timecode=%s", j->arg); break;
    }
    *allocated = !!j->text;
    return true;
}

bool ffov_free(uint64_t ptr) { av_freep(&ffov(ptr)->text); return true; }

bool ffov_warning(uint64_t ptr, uint64_t kind)
{
    FFCommandOption *j = ffov(ptr);
    switch (kind) {
    case 0: av_log(NULL, AV_LOG_WARNING, "Please use -b:a or -b:v, -b is ambiguous\n"); break;
    case 1: av_log(NULL, AV_LOG_WARNING, "Please use -profile:a or -profile:v, -profile is ambiguous\n"); break;
    case 2: av_log(NULL, AV_LOG_WARNING, "Please use -q:a or -q:v, -qscale is ambiguous\n"); break;
    case 3: av_log(NULL, AV_LOG_WARNING, "-%s is deprecated, use -/filter_complex %s instead\n", j->opt, j->arg); break;
    case 4: av_log(NULL, AV_LOG_ERROR, "stats_period %s must be positive.\n", j->arg); break;
    case 5: av_log(NULL, AV_LOG_WARNING, "%s is deprecated, set the 'creation_time' metadata tag instead.\n", j->opt); break;
    case 6: av_log(NULL, AV_LOG_FATAL, "Unable to get current time: %s\n", strerror(errno)); break;
    }
    return true;
}

bool ffov_stage_text(uint64_t ptr, uint64_t script, uint64_t *allocated)
{
    FFCommandOption *j = ffov(ptr);
    j->text = script ? read_file_to_string(j->arg) : av_strdup(j->arg);
    *allocated = !!j->text;
    return true;
}

bool ffov_grow(uint64_t ptr, uint64_t attachment, uint64_t *status)
{
    void *ctx = ffov(ptr)->ctx;
    if (attachment) {
        OptionsContext *o = ctx;
        *status = (int64_t)GROW_ARRAY(o->attachments, o->nb_attachments);
    } else {
        GlobalOptionsContext *go = ctx;
        *status = (int64_t)GROW_ARRAY(go->filtergraphs, go->nb_filtergraphs);
    }
    return true;
}

bool ffov_publish(uint64_t ptr, uint64_t attachment)
{
    FFCommandOption *j = ffov(ptr);
    if (attachment) {
        OptionsContext *o = j->ctx;
        o->attachments[o->nb_attachments-1] = j->text;
    } else {
        GlobalOptionsContext *go = j->ctx;
        go->filtergraphs[go->nb_filtergraphs-1] = j->text;
    }
    return true;
}

#define FFOV_STREAM_ID_SIZE 16

bool ffov_stream_id(uint64_t ptr, uint64_t colon, uint64_t size, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    OptionsContext *o = j->ctx;
    char field[FFOV_STREAM_ID_SIZE];
    memcpy(field, j->arg, size);
    field[size] = field[colon] = 0;
    *status = (int64_t)av_dict_set(&o->streamid, field, field + colon + 1, 0);
    return true;
}

bool ffov_id_error(uint64_t ptr)
{
    FFCommandOption *j = ffov(ptr);
    av_log(NULL, AV_LOG_FATAL, "Invalid value '%s' for option '%s', required syntax is 'index:value'\n",
           j->arg, j->opt);
    return true;
}

bool ffov_time(uint64_t ptr, uint64_t duration, uint64_t *status, uint64_t *timestamp)
{
    int64_t time;
    *status = (int64_t)av_parse_time(&time, ffov(ptr)->arg, !!duration);
    *timestamp = (int64_t)*status < 0 ? 0 : (uint64_t)time;
    return true;
}

bool ffov_date(uint64_t ptr, uint64_t timestamp, uint64_t *ok)
{
    FFCommandOption *j = ffov(ptr);
    time_t secs = (int64_t)timestamp / 1e6;
    struct tm utc = *gmtime(&secs);
    *ok = !!strftime(j->date, sizeof(j->date), "creation_time=%Y-%m-%dT%H:%M:%S%z", &utc);
    return true;
}

bool ffov_set_date(uint64_t ptr)
{
    FFCommandOption *j = ffov(ptr);
    parse_option(j->ctx, "metadata", j->date, options);
    return true;
}

bool ffov_period(uint64_t ptr, uint64_t time)
{
    stats_period = (int64_t)time;
    av_log(NULL, AV_LOG_INFO, "ffmpeg stats and -progress period set to %s.\n", ffov(ptr)->arg);
    return true;
}

bool ffov_open_progress(uint64_t ptr, uint64_t pipe, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    *status = (int64_t)avio_open2(&j->progress, pipe ? "pipe:" : j->arg, AVIO_FLAG_WRITE, &int_cb, NULL);
    return true;
}

bool ffov_progress_error(uint64_t ptr, uint64_t pipe, uint64_t status)
{
    av_log(NULL, AV_LOG_ERROR, "Failed to open progress URL \"%s\": %s\n",
           pipe ? "pipe:" : ffov(ptr)->arg, av_err2str((int)status));
    return true;
}

bool ffov_save_progress(uint64_t ptr) { progress_avio = ffov(ptr)->progress; return true; }

static AVDictionary **ffov_registry(uint64_t format) { return format ? &format_opts : &codec_opts; }
bool ffov_save_dict(uint64_t ptr, uint64_t format)
{
    AVDictionary **registry = ffov_registry(format);
    ffov(ptr)->saved[format] = *registry;
    *registry = NULL;
    return true;
}

bool ffov_restore_dict(uint64_t ptr, uint64_t format)
{
    FFCommandOption *j = ffov(ptr);
    OptionsContext *o = j->ctx;
    AVDictionary **registry = ffov_registry(format);
    av_dict_copy(format ? &o->g->format_opts : &o->g->codec_opts, *registry, 0);
    av_dict_free(registry);
    *registry = j->saved[format];
    return true;
}

bool ffov_default(uint64_t ptr, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    *status = (int64_t)opt_default(NULL, j->opt, j->arg);
    return true;
}

static int ffov_alias(void *ctx, const char *opt, const char *arg, unsigned mode)
{
    FFCommandOption job = { .ctx = ctx, .opt = opt, .arg = arg };
    uint64_t status;
    return vive_ffmpeg_alias((uintptr_t)&job, mode, (const uint8_t *)opt, strlen(opt),
                             (int64_t)AVERROR(ENOMEM), &status) ? (int)status : AVERROR_BUG;
}

static int ffov_text(void *ctx, const char *opt, const char *arg, int script, int attachment)
{
    FFCommandOption job = { .ctx = ctx, .opt = opt, .arg = arg };
    uint64_t status;
    return vive_ffmpeg_option_text((uintptr_t)&job, script, attachment, (int64_t)AVERROR(ENOMEM),
                                   (int64_t)AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}

static int opt_vstats_file(void *optctx, const char *opt, const char *arg);

bool ffov_stats_filename(uint64_t ptr, uint64_t *status)
{
    FFCommandOption *j = ffov(ptr);
    time_t now = time(NULL);
    struct tm *local = localtime(&now);
    if (!local) {
        *status = (int64_t)AVERROR(errno);
        return true;
    }
    snprintf(j->date, sizeof(j->date), "vstats_%02d%02d%02d.log",
             local->tm_hour, local->tm_min, local->tm_sec);
    *status = 0;
    return true;
}

bool ffov_save_filename(uint64_t ptr)
{
    FFCommandOption *j = ffov(ptr);
    opt_vstats_file(NULL, j->opt, j->date);
    return true;
}
