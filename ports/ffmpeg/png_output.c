/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "png_output.h"
#include "vive_core.h"

#include <string.h>
#include <zlib.h>

bool vive_png_encode_prefix(const uint8_t *, size_t, uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_png_encode_pass(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_png_encode_row(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *);
bool vive_png_encode_chunk(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

bool png_output_layout(const char *format, uint64_t *layout)
{
    static const struct { const char *name; uint64_t layout; } formats[] = {
        {"monob", 0x0100}, {"gray", 0x0800}, {"ya8", 0x0804}, {"rgb24", 0x0802},
        {"rgba", 0x0806}, {"pal8", 0x0803}, {"gray16be", 0x1000}, {"ya16be", 0x1004},
        {"rgb48be", 0x1002}, {"rgba64be", 0x1006},
    };
    for (size_t i = 0; i < sizeof formats / sizeof *formats; ++i) {
        if (!strcmp(format, formats[i].name)) {
            *layout = formats[i].layout;
            return true;
        }
    }
    return false;
}

enum { IDAT_SIZE = 4096, PREFIX_CAPACITY = 1102 };

struct Writer {
    FILE *file;
    z_stream z;
    uint8_t chunk[8 + IDAT_SIZE + 4];
};

static bool write_chunk(struct Writer *w, uint32_t kind, size_t payload)
{
    uint64_t n;
    return vive_png_encode_chunk(w->chunk, sizeof w->chunk, kind, payload, &n) &&
           fwrite(w->chunk, 1, n, w->file) == n;
}

static bool compress_row(struct Writer *w, const uint8_t *row, size_t n, int flush)
{
    w->z.next_in = (Bytef *)row;
    w->z.avail_in = (uInt)n;
    do {
        int status = deflate(&w->z, flush);
        if (status != Z_OK && status != Z_STREAM_END)
            return false;
        if (!w->z.avail_out || status == Z_STREAM_END) {
            size_t used = IDAT_SIZE - w->z.avail_out;
            if (used && !write_chunk(w, 0x49444154, used))
                return false;
            w->z.next_out = w->chunk + 8;
            w->z.avail_out = IDAT_SIZE;
        }
        if (status == Z_STREAM_END)
            return true;
    } while (w->z.avail_in || flush == Z_FINISH);
    return true;
}

bool png_output(FILE *file, const uint8_t *frame, size_t length, uint64_t width,
                uint64_t height, uint64_t layout, unsigned pred, bool adam7)
{
    uint64_t stride, prefix_size;
    uint8_t prefix[PREFIX_CAPACITY];
    const uint16_t one = 1;
    if (!vive_png_encode_plan(frame, length, width, height, layout, pred, adam7, &stride) ||
        !vive_png_encode_prefix(frame, length, prefix, sizeof prefix, width, height, layout,
                                adam7, *(const uint8_t *)&one, &prefix_size))
        return false;

    uint8_t *scratch = VV_MALLOC(3 * (size_t)stride + 1);
    if (!scratch)
        return false;
    struct Writer w = { .file = file };
    if (deflateInit(&w.z, Z_DEFAULT_COMPRESSION) != Z_OK) {
        VV_FREE(scratch);
        return false;
    }
    w.z.next_out = w.chunk + 8;
    w.z.avail_out = IDAT_SIZE;
    bool ok = fwrite(prefix, 1, prefix_size, file) == prefix_size;
    uint8_t *prior = scratch, *row = scratch + stride, *scan = scratch + 2 * stride;
    for (unsigned pass = adam7; ok && pass <= (adam7 ? 7u : 0u); ++pass) {
        uint64_t rows, row_bytes;
        ok = vive_png_encode_pass(width, height, layout, pass, &rows, &row_bytes);
        for (uint64_t i = 0; ok && i < rows; ++i) {
            uint64_t written;
            ok = vive_png_encode_row(frame, length, row, row_bytes, prior, i ? row_bytes : 0,
                                     scan, row_bytes + 1, width, height, layout, pass, i, pred, &written) &&
                 compress_row(&w, scan, written, Z_NO_FLUSH);
            uint8_t *swap = prior;
            prior = row;
            row = swap;
        }
    }
    ok = ok && compress_row(&w, NULL, 0, Z_FINISH) && write_chunk(&w, 0x49454e44, 0) &&
         fflush(file) == 0;
    if (deflateEnd(&w.z) != Z_OK)
        ok = false;
    VV_FREE(scratch);
    return ok;
}
