/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_option_files.h"

static const char *ffof_filename(uint64_t ptr) { return (const char *)(uintptr_t)ptr; }

bool ffof_exists(uint64_t ptr, uint64_t *exists)
{
    *exists = avio_check(ffof_filename(ptr), 0) == 0;
    return true;
}

bool ffof_prompt(uint64_t ptr, uint64_t *accepted)
{
    fprintf(stderr, "File '%s' already exists. Overwrite? [y/N] ", ffof_filename(ptr));
    fflush(stderr);
    term_exit();
    signal(SIGINT, SIG_DFL);
    *accepted = !!read_yesno();
    return true;
}

bool ffof_tty(void)
{
    term_init();
    return true;
}

bool ffof_input(uint64_t ptr, uint64_t i, uint64_t *uses_file, uint64_t *same)
{
    AVFormatContext *ctx = input_files[i]->ctx;
    *uses_file = !(ctx->iformat->flags & AVFMT_NOFILE);
    *same = *uses_file && !strcmp(ffof_filename(ptr), ctx->url);
    return true;
}

bool ffof_path_message(uint64_t ptr, uint64_t event, uint64_t i)
{
    const char *file = ffof_filename(ptr);
    switch (event) {
    case 0: fprintf(stderr, "Error, both -y and -n supplied. Exiting.\n"); break;
    case 1: av_log(NULL, AV_LOG_FATAL, "File '%s' already exists. Exiting.\n", file); break;
    case 2: av_log(NULL, AV_LOG_FATAL, "Not overwriting - exiting\n"); break;
    case 3:
        av_log(NULL, AV_LOG_FATAL, "Output %s same as Input #%d - exiting\n", file, (int)i);
        av_log(NULL, AV_LOG_WARNING, "FFmpeg cannot edit existing files in-place.\n");
        break;
    }
    return true;
}

typedef struct FFPresetFile {
    OptionsContext *options;
    const char *option, *arg;
    FILE *file;
    char path[1000], line[1000], split[1000], *value;
} FFPresetFile;

static int opt_default_new(OptionsContext *o, const char *opt, const char *arg);
static FFPresetFile *ffof(uint64_t ptr) { return (FFPresetFile *)(uintptr_t)ptr; }

bool ffof_open(uint64_t ptr, uint64_t *found)
{
    FFPresetFile *p = ffof(ptr);
    const char *codec = opt_match_per_type_str(&p->options->codec_names, *p->option);
    p->file = get_preset_file(p->path, sizeof(p->path), p->arg, *p->option == 'f', codec);
    *found = !!p->file;
    return true;
}

bool ffof_depth(uint64_t ptr, uint64_t depth) { ffof(ptr)->options->depth = depth; return true; }

bool ffof_next(uint64_t ptr, uint64_t *kind, uint64_t *route)
{
    FFPresetFile *p = ffof(ptr);
    uint64_t key_end, value_end;
    *kind = *route = 0;
    if (!fgets(p->line, sizeof(p->line), p->file))
        return true;

    size_t n = strlen(p->line);
    if (!vive_ffmpeg_preset_line((const uint8_t *)p->line, n, kind, &key_end, &value_end, route))
        return false;
    if (*kind == 3) {
        memcpy(p->split, p->line, n + 1);
        p->split[key_end] = p->split[value_end] = 0;
        p->value = p->split + key_end + 1;
    }
    return true;
}

bool ffof_apply(uint64_t ptr, uint64_t route, uint64_t *status)
{
    static const char *const codecs[] = { NULL, "codec:a", "codec:v", "codec:s", "codec:d" };
    FFPresetFile *p = ffof(ptr);
    if (route == 5)
        *status = (int64_t)opt_default_new(p->options, p->split, p->value);
    else
        *status = (int64_t)parse_option(p->options, route ? codecs[route] : p->split, p->value, options);
    return true;
}

bool ffof_preset_message(uint64_t ptr, uint64_t event)
{
    FFPresetFile *p = ffof(ptr);
    switch (event) {
    case 0: av_log(NULL, AV_LOG_ERROR, "too deep recursion\n"); break;
    case 1: av_log(NULL, AV_LOG_FATAL, "Please use -preset <speed> -qp 0\n"); break;
    case 2: av_log(NULL, AV_LOG_FATAL, "File for preset '%s' not found\n", p->arg); break;
    case 3: av_log(NULL, AV_LOG_FATAL, "%s: Invalid syntax: '%s'\n", p->path, p->line); break;
    case 4: av_log(NULL, AV_LOG_DEBUG, "ffpreset[%s]: set '%s' = '%s'\n", p->path, p->split, p->value); break;
    case 5:
        av_log(NULL, AV_LOG_FATAL, "%s: Invalid option or argument: '%s', parsed as '%s' = '%s'\n",
               p->path, p->line, p->split, p->value);
        break;
    }
    return true;
}

bool ffof_close(uint64_t ptr) { fclose(ffof(ptr)->file); return true; }
