/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "command_args.h"
#include <string.h>

bool mpa_input_requested(int argc, char **argv)
{
    const char *format = NULL;
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "-i")) break;
        if (!strcmp(argv[i], "-f") && i + 1 < argc) format = argv[++i];
    }
    return format && !strcmp(format, "mp3");
}

/* Only the standard pipe descriptors belong to the raw command. */
static const char *local_path(const char *url, const char *pipe)
{
    if (!strncmp(url, "file:", 5)) return !strcmp(url + 5, "-") ? "./-" : url + 5;
    if (!strcmp(url, "pipe:") || !strcmp(url, pipe)) return "-";
    return !strncmp(url, "pipe:", 5) || strstr(url, "://") ? NULL : url;
}

static bool audio_codec_option(const char *s)
{
    if (!strcmp(s, "-acodec")) return true;
    if (strncmp(s, "-c", 2)) return false;
    const char *spec = !strncmp(s, "-codec", 6) ? s + 6 : s + 2;
    return !*spec || !strcmp(spec, ":0") || !strcmp(spec, ":a") || !strcmp(spec, ":a:0");
}

bool mpa_command_args(int argc, char **argv, struct MpaCommandArgs *opts)
{
    struct MpaCommandArgs o = {.log = MPA_INFO};
    const char *from = NULL, *to = NULL, *decoder = NULL, *encoder = NULL;
    bool no_overwrite = false, mapped = false;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (o.output) return false;
        if (!strcmp(s, "-y")) o.overwrite = true;
        else if (!strcmp(s, "-n")) no_overwrite = true;
        else if (!strcmp(s, "-hide_banner") || !strcmp(s, "-nostdin") || !strcmp(s, "-nostats") || !strcmp(s, "-xerror")) continue;
        else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc) {
            const char *level = argv[++i];
            if (!strcmp(level, "quiet")) o.log = MPA_QUIET;
            else if (!strcmp(level, "error")) o.log = MPA_ERROR;
            else if (!strcmp(level, "info")) o.log = MPA_INFO;
            else return false;
        } else if (!strcmp(s, "-f") && i + 1 < argc) {
            if (o.input) to = argv[++i]; else from = argv[++i];
        } else if (!strcmp(s, "-i") && !o.input && i + 1 < argc) o.input = argv[++i];
        else if (audio_codec_option(s) && i + 1 < argc) {
            if (o.input) encoder = argv[++i]; else decoder = argv[++i];
        } else if (!strcmp(s, "-map") && o.input && i + 1 < argc) {
            const char *spec = argv[++i];
            if (mapped || (strcmp(spec, "0:a:0") && strcmp(spec, "0:a") && strcmp(spec, "0:0"))) return false;
            mapped = true;
        } else if (o.input && (s[0] != '-' || !strcmp(s, "-"))) o.output = s;
        else return false;
    }
    if (!from || strcmp(from, "mp3") || !o.input || !to || !o.output || (o.overwrite && no_overwrite)) return false;
    if (decoder) {
        if (!strcmp(decoder, "mp3")) o.decoder = MPA_FIXED;
        else if (!strcmp(decoder, "mp3float")) o.decoder = MPA_FLOAT;
        else return false;
    }
    if (!strcmp(to, "s16le")) o.format = MPA_S16LE;
    else if (!strcmp(to, "f32le")) o.format = MPA_F32LE;
    else return false;
    if (encoder && strcmp(encoder, o.format == MPA_S16LE ? "pcm_s16le" : "pcm_f32le")) return false;
    o.input = local_path(o.input, "pipe:0");
    o.output = local_path(o.output, "pipe:1");
    if (!o.input || !o.output) return false;
    *opts = o;
    return true;
}
