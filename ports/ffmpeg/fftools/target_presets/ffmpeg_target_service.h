/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_target_presets.h"
typedef struct { OptionsContext *options; const char *arg; } FFViveTarget;
bool fftg_inputs(uint64_t *n) { *n = nb_input_files; return true; }
bool fftg_streams(uint64_t file, uint64_t *n) { *n = input_files[file]->nb_streams; return true; }
bool fftg_rate(uint64_t file, uint64_t index, uint64_t *video, uint64_t *den, uint64_t *num)
{
    const AVStream *s = input_files[file]->ctx->streams[index];
    *video = s->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    *den = s->time_base.den; *num = s->time_base.num; return true;
}
bool fftg_norm(uint64_t norm) { av_log(NULL, AV_LOG_INFO, "Assuming %s for target.\n", norm ? "NTSC" : "PAL"); return true; }
bool fftg_error(uint64_t job, uint64_t kind, uint64_t off)
{
    FFViveTarget *j = (void *)(uintptr_t)job;
    if (kind) av_log(NULL, AV_LOG_ERROR, "Unknown target: %s\n", j->arg + off);
    else {
        av_log(NULL, AV_LOG_FATAL, "Could not determine norm (PAL/NTSC/NTSC-Film) for target.\n");
        av_log(NULL, AV_LOG_FATAL, "Please prefix target with \"pal-\", \"ntsc-\" or \"film-\",\n");
        av_log(NULL, AV_LOG_FATAL, "or set a framerate with \"-r xxx\".\n");
    }
    return true;
}
bool fftg_assign(uint64_t job, uint64_t mode, const uint8_t *key, size_t key_len, const uint8_t *value, size_t value_len)
{
    FFViveTarget *j = (void *)(uintptr_t)job;
    char k[key_len + 1], v[value_len + 1];
    memcpy(k, key, key_len); k[key_len] = 0;
    memcpy(v, value, value_len); v[value_len] = 0;
    switch (mode) {
    case 0: parse_option(j->options, k, v, options); break;
    case 1: opt_default(NULL, k, v); break;
    case 2: opt_video_codec(j->options, k, v); break;
    case 3: opt_audio_codec(j->options, k, v); break;
    }
    return true;
}
bool fftg_preload(uint64_t job)
{
    ((FFViveTarget *)(uintptr_t)job)->options->mux_preload = (36000 + 3 * 1200) / 90000.0;
    return true;
}
bool fftg_finish(uint64_t job)
{
    OptionsContext *o = ((FFViveTarget *)(uintptr_t)job)->options;
    av_dict_copy(&o->g->codec_opts, codec_opts, AV_DICT_DONT_OVERWRITE);
    av_dict_copy(&o->g->format_opts, format_opts, AV_DICT_DONT_OVERWRITE);
    return true;
}
