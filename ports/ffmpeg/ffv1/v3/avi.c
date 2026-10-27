/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "../../avi/avi.h"
#include <unistd.h>

typedef bool Begin(uint64_t, uint64_t, const uint8_t *, size_t);
typedef bool Picture(const uint8_t *, size_t);
typedef int Next(const uint8_t **, size_t *, int *);

struct Decode { Begin *begin; Picture *picture; };

static bool begin(void *ctx, const struct AviFile *movie)
{
    const struct AviTrack *s = &movie->track[0];
    return movie->streams == 1 && s->kind == AVI_VIDEO && s->codec == 0x46465631 &&
           ((struct Decode *)ctx)->begin(s->width, s->height, s->strf.data + 40, s->extra);
}

static bool picture(void *ctx, const struct AviFile *movie, const struct AviPacket *packet, const uint8_t *bytes)
{
    (void)movie;
    return ((struct Decode *)ctx)->picture(bytes, packet->size);
}

static FILE *open_stream(int fd, const char *mode)
{
    int own = dup(fd);
    if (own < 0) return NULL;
    FILE *f = fdopen(own, mode);
    if (!f) close(own);
    return f;
}

const char *ffv3_avi_decode(int fd, Begin *on_begin, Picture *on_picture)
{
    FILE *f = open_stream(fd, "rb");
    if (!f) return "cannot open AVI input";
    struct AviFile movie = {0};
    struct Decode ctx = { on_begin, on_picture };
    const char *err = avi_read(f, &movie, begin, picture, &ctx);
    avi_clear(&movie);
    if (fclose(f) && !err) err = "cannot close AVI input";
    return err;
}

const char *ffv3_avi_write(int fd, uint8_t *avih, uint8_t *strh, uint8_t *strf, size_t format_size,
                           unsigned int scale, unsigned int rate, Next *next)
{
    FILE *f = open_stream(fd, "wb");
    if (!f) return "cannot open AVI output";
    struct AviFile movie = {
        .streams = 1, .avih = {avih, 56},
        .track = {{ .kind = AVI_VIDEO, .scale = scale, .rate = rate, .strh = {strh, 56},
                    .strf = {strf, format_size} }},
    };
    struct AviWriter *writer = avi_writer_new(f, ftello(f) == 0, 0, 0);
    const char *err = writer && avi_writer_begin(writer, &movie) ? NULL : "cannot write AVI header";
    struct AviPacket p = { .duration = 1 };
    while (!err) {
        const uint8_t *bytes;
        size_t n;
        int key, status = next(&bytes, &n, &key);
        if (status < 0) err = "FFV1 packet producer refused";
        if (status <= 0) break;
        p.size = n;
        p.key = key;
        if (!avi_writer_packet(writer, &movie, &p, bytes)) err = "cannot write AVI packet";
        p.dts++;
    }
    if (!err && !avi_writer_end(writer)) err = "cannot write AVI trailer";
    avi_writer_free(writer);
    if (fclose(f) && !err) err = "cannot close AVI output";
    return err;
}
