/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "mov.h"
#include <errno.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

enum Action { PROBE, COPY, SEEK, SEEK_COPY };
struct Output { enum Action action; size_t stream; };

static bool streams(void *opaque, const struct MovFile *m)
{
    struct Output *out = opaque;
    if (out->action != PROBE) return out->stream < m->tracks;
    for (size_t i = 0; i < m->tracks; ++i) {
        const struct MovTrack *t = &m->track[i];
        printf("S\t%zu\t%u\t%s\t%u\t%u\t%u\t%u\t%u\t%zu\n", i, t->id,
               t->codec == MOV_AAC ? "aac" : "h264", t->scale, t->width, t->height,
               t->rate, t->channels, t->config.size);
    }
    return !fflush(stdout);
}

static bool item(void *opaque, const struct MovFile *m, const struct MovPacket *p, const uint8_t *bytes)
{
    struct Output *out = opaque;
    (void)m;
    if (out->action == COPY || out->action == SEEK_COPY) {
        if (p->stream != out->stream) return true;
        if (fwrite(bytes, 1, (size_t)p->size, stdout) != p->size) return false;
    } else {
        printf("P\t%zu\t%"PRId64"\t%"PRId64"\t%"PRIu64"\t%"PRIu64"\t%"PRIu64
               "\t%c%c%c\t%"PRIu64"\t%"PRIu64"\n", p->stream, p->pts, p->dts, p->duration, p->size,
               p->position, p->key ? 'K' : '_', p->discard ? 'D' : '_', p->corrupt ? 'C' : '_',
               p->skip_start, p->skip_end);
    }
    return !fflush(stdout);
}

static bool number(const char *arg, int64_t *value)
{
    char *end;
    errno = 0;
    intmax_t n = strtoimax(arg, &end, 10);
    if (errno || !*arg || *end) return false;
    *value = n;
    return true;
}

int main(int argc, char **argv)
{
    if (vive_mov_requested(argc, argv)) return vive_mov_command(argc, argv);
    struct Output out = {0};
    int64_t stream, tick = 0;
    if (argc == 3 && !strcmp(argv[1], "--probe")) out.action = PROBE;
    else if (argc == 4 && !strcmp(argv[1], "--copy") && number(argv[2], &stream) && stream >= 0) {
        out.action = COPY; out.stream = (size_t)stream;
    } else if (argc == 5 && (!strcmp(argv[1], "--seek") || !strcmp(argv[1], "--seek-copy")) &&
               number(argv[2], &stream) && stream >= 0 && number(argv[3], &tick)) {
        out.action = !strcmp(argv[1], "--seek") ? SEEK : SEEK_COPY;
        out.stream = (size_t)stream;
    } else {
        fputs("usage: vive-mov --probe INPUT | --copy STREAM INPUT | --seek STREAM TICK INPUT\n", stderr);
        return 1;
    }
    const char *src = argv[argc-1];
    FILE *f = !strcmp(src, "-") ? stdin : fopen(src, "rb");
    if (!f) { perror(src); return 1; }
    struct MovFile m = {0};
    bool seeking = out.action == SEEK || out.action == SEEK_COPY;
    const char *err = mov_read(f, &m, streams, seeking ? NULL : item, &out);
    if (!err && seeking) {
        const struct MovPacket *p = mov_seek(&m, out.stream, tick);
        if (!p) err = "no indexed keyframe";
        else if (!mov_read_indexed(f, &m, p, item, &out)) err = "cannot read indexed packet";
    }
    if (m.media_warning) fprintf(stderr, "MOV: %s\n", m.media_warning);
    mov_clear(&m);
    if (f != stdin) fclose(f);
    if (err) fprintf(stderr, "MOV: %s\n", err);
    return !!err;
}
