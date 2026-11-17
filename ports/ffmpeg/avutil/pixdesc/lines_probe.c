/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/pixdesc.h"

/* Emit every change to the caller's complete arena, including plane and
   sample padding. The catalogue and synthetic descriptors use the same API. */
static union { uint32_t align; uint8_t bytes[4096]; } arena;
static uint8_t initial[sizeof(arena)];
static unsigned cases, catalogue, custom, palettes;
static long selected = -1;

static void observe(const AVPixFmtDescriptor *desc, int component, int op, int palette,
                    int x, int y, int w, int reverse, int alias)
{
    unsigned id = cases++;
    if (selected >= 0 && id != selected) return;
    uint8_t *bank = arena.bytes;
    uint8_t *plane[4];
    const uint8_t *read_plane[4];
    int pitch[4];
    for (unsigned i = 0; i < sizeof(initial); i++)
        initial[i] = (i * 29 + (i / 11) * 13 + (id & 255)) ^ (i >> 3);
    for (int p = 0; p < 4; p++) {
        pitch[p] = (reverse ? -1 : 1) * (128 + 4 * p);
        plane[p] = bank + 640 + 288 * p;
    }
    if (palette) plane[1] = bank + 1904;
    int p = desc->comp[component].plane;
    if (p < 0 || p > 3) abort();
    ptrdiff_t row = plane[p] - bank + y * pitch[p];
    ptrdiff_t values = 3296;
    if (alias == 1) values = (row + 4) & ~(ptrdiff_t)3;
    if (alias == 2) values = (row - 4) & ~(ptrdiff_t)3;
    if (alias == 3) {
        values = plane[1] - bank + 16;
        memset(initial + row - 32, 4, 128);
    }
    if (alias == 4) {
        /* The input line, palette and writable samples can all share bytes. */
        plane[1] = bank + ((row - 32) & ~(ptrdiff_t)3);
        values = plane[1] - bank + 24;
        memset(initial + row - 32, 6, 128);
    }
    for (p = 0; p < 4; p++) read_plane[p] = plane[p];
    memcpy(bank, initial, sizeof(initial));
    int element = (op % 4 == 2) ? 4 : (op % 4 == 3) ? 3 : 2;
    if (selected >= 0)
        fprintf(stderr, "case %u %s component %d op %d palette %d x %d y %d w %d reverse %d alias %d\n",
                id, desc->name, component, op, palette, x, y, w, reverse, alias);
    if (op == 0)
        av_read_image_line((uint16_t *)(bank + values), read_plane, pitch, desc,
                           x, y, component, w, palette);
    else if (op < 4)
        av_read_image_line2(bank + values, read_plane, pitch, desc, x, y, component, w, palette, element);
    else if (op == 4)
        av_write_image_line((uint16_t *)(bank + values), plane, pitch, desc, x, y, component, w);
    else
        av_write_image_line2(bank + values, plane, pitch, desc, x, y, component, w, element);

    uint8_t result[3 * sizeof(initial) + 2];
    unsigned size = 2;
    for (unsigned i = 0; i < sizeof(initial); i++)
        if (initial[i] != bank[i]) {
            result[size++] = i;
            result[size++] = i >> 8;
            result[size++] = bank[i];
        }
    result[0] = (size - 2) & 255;
    result[1] = (size - 2) >> 8;
    if (fwrite(result, 1, size, stdout) != size) abort();
}

static void exercise(const AVPixFmtDescriptor *d, int c, int heldout)
{
    for (int op = 0; op < (heldout ? 8 : 7); op++) {
        if (!heldout && op == 3) continue;
        observe(d, c, op, 0, 0, 0, 0, 0, 0);
        observe(d, c, op, 0, 0, 1, 1, 1, 0);
        observe(d, c, op, 0, 3, 1, 19, 0, 0);
        observe(d, c, op, 0, 1, 1, 15, 1, 1);
        observe(d, c, op, 0, 0, 0, 11, 0, 2);
        if (heldout) observe(d, c, op, 0, -2, -1, 9, 1, 0);
        if (op < 4 && (d->flags & AV_PIX_FMT_FLAG_PAL)) {
            for (int alias = 0; alias < 5; alias++) {
                observe(d, c, op, 1, 0, 0, 11, 0, alias);
                palettes++;
            }
        }
    }
}

int main(int argc, char **argv)
{
    if (argc > 1) selected = strtol(argv[1], NULL, 10);
    for (int f = 0; f < AV_PIX_FMT_NB; f++) {
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f);
        if (!d) continue;
        catalogue++;
        for (int c = 0; c < 4; c++) exercise(d, c, 0);
    }
    static const struct {
        int flags, step, offset, shift, depth;
    } fields[] = {
        {0, 1, 0, 0, 8}, {1, 2, -1, 1, 6}, {0, 5, -2, 3, 12}, {1, 7, 2, 7, 9},
        {0, -3, 2, 3, 17}, {1, 0, -2, 7, 22}, {1, 4, -2, 0, 32},
        {4, 1, -3, 6, 1}, {4, 2, 0, 4, 2}, {4, 4, 2, 5, 2}, {4, 8, 1, 0, 7},
        {4, -1, 2, 3, 1}, {4, 0, 3, 4, 2}, {4, 12, 0, 11, 24},
        {4, 32, 5, 12, 27}, {5, 48, 3, 12, 32}, {0, 0, 0, 0, 0},
        {2, 1, 0, 0, 8}, {6, 2, 0, 0, 2}, {6, 32, 3, 0, 4},
    };
    for (unsigned i = 0; i < sizeof(fields) / sizeof(*fields); i++) {
        AVPixFmtDescriptor d = {.name = "custom", .nb_components = 4, .flags = fields[i].flags};
        for (int c = 0; c < 4; c++) {
            d.comp[c] = (AVComponentDescriptor){(c + 2) % 4, fields[i].step, fields[i].offset,
                                                fields[i].shift, fields[i].depth};
            exercise(&d, c, 1);
        }
        custom++;
    }
    fprintf(stderr, "{\"descriptors\":%u,\"custom_descriptors\":%u,\"palette_calls\":%u,\"calls\":%u}\n",
            catalogue, custom, palettes, cases);
    return 0;
}
