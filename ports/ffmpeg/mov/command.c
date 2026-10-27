/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "mov.h"
#include "checked.h"
#include "../media.h"
#include <string.h>

static bool extension(const char *name)
{
    const char *dot = strrchr(name, '.');
    return dot && (!strcmp(dot, ".mov") || !strcmp(dot, ".mp4") || !strcmp(dot, ".m4a"));
}

static bool mov_format(const char *fmt)
{
    return !strcmp(fmt, "mov") || !strcmp(fmt, "mp4");
}

bool vive_mov_requested(int argc, char **argv)
{
    bool input = false, copy = false, output = false;
    const char *format = NULL;
    for (int i = 1; i+1 < argc; ++i) {
        if (!strcmp(argv[i], "-f")) {
            const char *name = argv[++i];
            if (!input) format = name;
            else output = !strcmp(name, "data") || !strcmp(name, "adts");
        } else if (!strcmp(argv[i], "-i")) {
            const char *name = argv[++i];
            input = format ? mov_format(format) : extension(name);
            if (!input) return false;
        } else if (!strcmp(argv[i], "-c") || !strcmp(argv[i], "-c:a") || !strcmp(argv[i], "-c:v"))
            copy = !strcmp(argv[++i], "copy");
    }
    return input && copy && output;
}

struct Copy {
    FILE *input, *output;
    const char *destination, *map;
    size_t stream;
    bool overwrite, adts;
};

static bool dest(struct Copy *c)
{
    if (!c->output) c->output = open_output(c->input, c->destination, c->overwrite);
    return c->output != NULL;
}

static bool select_track(void *opaque, const struct MovFile *m)
{
    struct Copy *c = opaque;
    unsigned codec = !strcmp(c->map, "0:a:0") ? MOV_AAC : !strcmp(c->map, "0:v:0") ? MOV_AVC : 0;
    for (size_t i = 0; i < m->tracks; ++i) {
        char map[24];
        snprintf(map, sizeof map, "0:%zu", i);
        if ((codec && m->track[i].codec == codec) || !strcmp(c->map, map)) {
            c->stream = i;
            return !c->adts || m->track[i].codec == MOV_AAC;
        }
    }
    return false;
}

static bool copy_packet(void *opaque, const struct MovFile *m, const struct MovPacket *p, const uint8_t *data)
{
    struct Copy *c = opaque;
    if (p->stream != c->stream) return true;
    if (!dest(c)) return false;
    if (c->adts) {
        const struct MovTrack *t = &m->track[p->stream];
        uint8_t header[7];
        uint64_t length;
        if (!vive_mov_adts(header, sizeof header, t->rate_index, t->layout, p->size, &length) ||
            fwrite(header, 1, length, c->output) != length) return false;
    }
    return fwrite(data, 1, (size_t)p->size, c->output) == p->size &&
           (c->output != stdout || !fflush(stdout));
}

int vive_mov_command(int argc, char **argv)
{
    struct Copy c = {0};
    struct MovFile m = {0};
    const char *src = NULL, *outfmt = NULL;
    bool copy = false;
    for (int i = 1; i < argc; ++i) {
        const char *arg = argv[i];
        if (!strcmp(arg, "-y") || !strcmp(arg, "-n")) c.overwrite = arg[1] == 'y';
        else if (!strcmp(arg, "-xerror")) m.strict = true;
        else if (!strcmp(arg, "-hide_banner") || !strcmp(arg, "-nostdin") || !strcmp(arg, "-nostats")) continue;
        else if ((!strcmp(arg, "-v") || !strcmp(arg, "-loglevel")) && i+1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (!strcmp(arg, "-i") && !src && i+1 < argc) src = argv[++i];
        else if (!strcmp(arg, "-f") && i+1 < argc) {
            const char *fmt = argv[++i];
            if (src) outfmt = fmt;
            else if (!mov_format(fmt)) return 2;
        } else if (!strcmp(arg, "-map") && !c.map && i+1 < argc) c.map = argv[++i];
        else if ((!strcmp(arg, "-c") || !strcmp(arg, "-c:a") || !strcmp(arg, "-c:v")) &&
                 i+1 < argc && !strcmp(argv[i+1], "copy")) { copy = true; ++i; }
        else if (src && !c.destination && (*arg != '-' || !strcmp(arg, "-"))) c.destination = arg;
        else return 2;
    }
    if (!src || !outfmt || !c.destination || !c.map || !copy || (strcmp(outfmt, "data") && strcmp(outfmt, "adts")))
        return 2;
    c.adts = !strcmp(outfmt, "adts");
    if (!strcmp(c.destination, "pipe:1")) c.destination = "-";
    c.input = !strcmp(src, "-") || !strcmp(src, "pipe:0") ? stdin : fopen(src, "rb");
    if (!c.input) { perror(src); return 1; }
    const char *err = mov_read(c.input, &m, select_track, copy_packet, &c);
    if (!err && !dest(&c)) err = "cannot open output";
    if (c.output && (c.output == stdout ? fflush(c.output) : fclose(c.output))) err = "cannot close output";
    if (c.input != stdin) fclose(c.input);
    int status = !!err;
    if (m.media_warning) {
        fprintf(stderr, "MOV: %s\n", m.media_warning);
        /* FFmpeg's AVERROR_INVALIDDATA is the negative little-endian tag INDA. */
        if (!err && m.strict) status = -INT32_C(0x41444e49);
    }
    mov_clear(&m);
    if (err) fprintf(stderr, "MOV: %s\n", err);
    return status;
}
