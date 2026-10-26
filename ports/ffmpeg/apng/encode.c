/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "apng.h"
#include "../png_output.h"
#include <stdlib.h>

bool vive_apng_prefix(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_apng_encode_control(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_apng_encode_data(const uint8_t *, size_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_png_encode_chunk(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static bool frame_control(uint8_t control[38], uint64_t width, uint64_t height,
                          const struct ApngFrame *f, uint64_t seq, bool default_image)
{
    uint64_t size;
    return vive_apng_encode_control(control, 38, width, height, f->width, f->height, f->x, f->y,
                                    f->delay_num, f->delay_den, f->dispose, f->blend,
                                    seq, default_image, &size);
}

static bool write_image(FILE *output, const uint8_t *rgba, size_t size, uint64_t width,
                        uint64_t height, unsigned pred, bool adam7, bool fdat, uint64_t *sequence)
{
    /* The existing PNG writer owns scanline filtering, Adam7 passes and zlib
     * streaming. Only one compressed frame needs to live across this boundary. */
    char *png = NULL;
    size_t length = 0;
    FILE *memory = open_memstream(&png, &length);
    if (!memory) return false;
    bool ok = png_output(memory, rgba, size, width, height, 0x0806, pred, adam7);
    if (fclose(memory)) ok = false;
    uint8_t *chunk = length <= SIZE_MAX - 4 ? malloc(length + 4) : NULL;
    ok = ok && chunk;
    uint64_t pos = 33;
    while (ok && pos < length) {
        uint64_t next, after, written;
        ok = vive_apng_encode_data((uint8_t *)png, length, pos, chunk, length + 4, *sequence,
                                   fdat, &next, &after, &written) &&
             fwrite(chunk, 1, written, output) == written;
        if (ok) { pos = next; *sequence = after; }
    }
    free(chunk);
    free(png);
    return ok;
}

bool apng_encode(FILE *output, uint64_t width, uint64_t height, uint64_t plays,
                 const struct ApngPatch *patches, size_t count,
                 const uint8_t *poster, size_t poster_size, unsigned pred, bool adam7)
{
    uint8_t header[53], control[38], end[12];
    uint64_t n, stride;
    if (!output || !patches || (!poster && poster_size) ||
        !vive_apng_prefix(header, sizeof header, width, height, count, plays, adam7, &n))
        return false;
    if (poster && !vive_png_encode_plan(poster, poster_size, width, height, 0x0806, pred, adam7, &stride))
        return false;
    for (size_t i = 0; i < count; ++i) {
        const struct ApngPatch *p = &patches[i];
        if (!frame_control(control, width, height, &p->frame, 0, !i) ||
            !vive_png_encode_plan(p->rgba, p->size, p->frame.width, p->frame.height, 0x0806, pred, adam7, &stride))
            return false;
    }
    uint64_t sequence = 0;
    if (fwrite(header, 1, n, output) != n ||
        (poster && !write_image(output, poster, poster_size, width, height, pred, adam7, false, &sequence)))
        return false;
    for (size_t i = 0; i < count; ++i) {
        const struct ApngPatch *p = &patches[i];
        if (!frame_control(control, width, height, &p->frame, sequence++, !i) ||
            fwrite(control, 1, sizeof control, output) != sizeof control ||
            !write_image(output, p->rgba, p->size, p->frame.width, p->frame.height,
                         pred, adam7, poster || i > 0, &sequence))
            return false;
    }
    return vive_png_encode_chunk(end, sizeof end, 0x49454e44, 0, &n) &&
           fwrite(end, 1, n, output) == n && fflush(output) == 0;
}
