/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "command.h"
#include "client.h"
#include "../media.h"
#include <errno.h>
#include <string.h>
#include <libavutil/error.h>
#include <libavutil/log.h>

bool mpa_command_requested(int argc, char **argv)
{
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "-i")) return false;
        if (!strcmp(argv[i], "-f") && i + 1 < argc && !strcmp(argv[i + 1], "mp3")) return true;
    }
    return false;
}

struct Options {
    const char *input, *output;
    enum MpaDecoder decoder;
    enum MpaOutput format;
    int verbosity;
    bool overwrite;
};

static bool options(int argc, char **argv, struct Options *o)
{
    const char *from = NULL, *to = NULL, *encoder = NULL;
    o->verbosity = AV_LOG_INFO;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y") || !strcmp(s, "-n")) o->overwrite = s[1] == 'y';
        else if (!strcmp(s, "-hide_banner") || !strcmp(s, "-nostdin") || !strcmp(s, "-nostats") || !strcmp(s, "-xerror")) continue;
        else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc) {
            const char *level = argv[++i];
            if (!strcmp(level, "quiet")) o->verbosity = AV_LOG_QUIET;
            else if (!strcmp(level, "error")) o->verbosity = AV_LOG_ERROR;
            else if (!strcmp(level, "info")) o->verbosity = AV_LOG_INFO;
            else return false;
        } else if (!strcmp(s, "-f") && i + 1 < argc) {
            const char **slot = o->input ? &to : &from;
            if (*slot) return false;
            *slot = argv[++i];
        } else if (!strcmp(s, "-i") && i + 1 < argc && !o->input) o->input = argv[++i];
        else if (!strcmp(s, "-c:a") && i + 1 < argc) {
            const char *codec = argv[++i];
            if (o->input) encoder = codec;
            else if (!strcmp(codec, "mp3")) o->decoder = MPA_FIXED;
            else if (!strcmp(codec, "mp3float")) o->decoder = MPA_FLOAT;
            else return false;
        } else if (o->input && !o->output && (s[0] != '-' || !strcmp(s, "-"))) o->output = s;
        else return false;
    }
    if (!from || strcmp(from, "mp3") || !o->input || !to || !o->output) return false;
    if (!strcmp(to, "s16le")) o->format = MPA_S16LE;
    else if (!strcmp(to, "f32le")) o->format = MPA_F32LE;
    else return false;
    return !encoder || !strcmp(encoder, o->format == MPA_S16LE ? "pcm_s16le" : "pcm_f32le");
}

/* Only the standard pipe descriptors belong to this raw command. */
static const char *local_path(const char *url, const char *pipe)
{
    if (!strncmp(url, "file:", 5)) return !strcmp(url + 5, "-") ? "./-" : url + 5;
    if (!strcmp(url, "pipe:") || !strcmp(url, pipe)) return "-";
    return !strncmp(url, "pipe:", 5) || strstr(url, "://") ? NULL : url;
}

int mpa_command(int argc, char **argv)
{
    struct Options opts = {0};
    if (!options(argc, argv, &opts)) {
        fputs("usage: vive-ffmpeg [-y] [-c:a mp3|mp3float] -f mp3 -i INPUT -f s16le|f32le OUTPUT\n", stderr);
        return 2;
    }
    const char *src = local_path(opts.input, "pipe:0"), *dst = local_path(opts.output, "pipe:1");
    if (!src || !dst) return 2;
    av_log_set_level(opts.verbosity);
    FILE *input = !strcmp(src, "-") ? stdin : fopen(src, "rb");
    if (!input) { perror(src); return 1; }
    struct MpaClient *client = NULL;
    int ret = mpa_client_open(&client, input, input != stdin, opts.decoder, opts.format);
    if (ret >= 0) {
        if (opts.verbosity >= AV_LOG_INFO)
            fprintf(stderr, "mp3: %s (%s), libavformat presentation\n", mpa_client_route(client), mpa_client_decoder(client));
        FILE *output = open_output(input, dst, opts.overwrite);
        if (!output) ret = AVERROR(errno);
        else {
            ret = mpa_client_write(client, output);
            if (output != stdout && fclose(output) && ret >= 0) ret = AVERROR(errno);
        }
    }
    mpa_client_close(&client);
    if (input != stdin && fclose(input) && ret >= 0) ret = AVERROR(errno);
    if (ret < 0 && opts.verbosity >= AV_LOG_ERROR) fprintf(stderr, "mp3: %s\n", av_err2str(ret));
    return ret < 0;
}
