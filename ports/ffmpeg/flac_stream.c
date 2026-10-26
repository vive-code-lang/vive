/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "flac_stream.h"
#include "media.h"

#include <errno.h>
#include <stdlib.h>
#include <unistd.h>

bool vive_flac_stream_start(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_flac_stream_block(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_flac_stream_layout(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_stream_packet(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t *, uint64_t *);

enum { SCAN_STATE = 128, READ_CHUNK = 65536 };

static ssize_t read_some(int fd, uint8_t *dst, size_t n) {
    ssize_t count;
    do count = read(fd, dst, n); while (count < 0 && errno == EINTR);
    return count;
}

static bool read_exact(int fd, uint8_t *dst, size_t n) {
    while (n) {
        ssize_t count = read_some(fd, dst, n);
        if (count <= 0) return false;
        dst += count;
        n -= (size_t)count;
    }
    return true;
}

static bool metadata(struct FlacReader *r, uint64_t kind, size_t n) {
    if (kind == 4 && n) {
        uint8_t *comment = malloc(n);
        if (!comment) return false;
        bool ok = read_exact(r->fd, comment, n) &&
                  vive_flac_stream_layout(comment, n, r->channels, r->mask, &r->mask);
        free(comment);
        return ok;
    }
    uint8_t discard[4096];
    while (n) {
        size_t step = n < sizeof discard ? n : sizeof discard;
        if (!read_exact(r->fd, discard, step)) return false;
        n -= step;
    }
    return true;
}

bool flac_reader_open(struct FlacReader *reader, FILE *input) {
    struct FlacReader r = { .fd = fileno(input) };
    uint8_t header[42];
    uint64_t last;
    if (!read_exact(r.fd, header, sizeof header) ||
        !vive_flac_stream_start(header, sizeof header, &r.channels, &r.rate, &r.bps,
                                &r.max_block, &r.declared, &r.mask, &last))
        return false;
    while (!last) {
        uint64_t kind, length;
        if (!read_exact(r.fd, header, 4) || !vive_flac_stream_block(header, 4, &kind, &length, &last) ||
            !metadata(&r, kind, (size_t)length))
            return false;
    }
    *reader = r;
    return true;
}

/* Reserve storage before consuming more input. A frame may grow past the
   read chunk size; STREAMINFO's optional maximum frame size may be zero. */
static bool reserve(struct FlacReader *r, size_t need) {
    if (need <= r->capacity) return true;
    size_t cap = r->capacity <= SIZE_MAX / 2 ? r->capacity * 2 : need;
    if (cap < 4096) cap = 4096;
    if (cap < need) cap = need;
    uint8_t *packet = realloc(r->packet, cap);
    if (!packet) return false;
    r->packet = packet;
    r->capacity = cap;
    return true;
}

bool flac_reader_frame(struct FlacReader *r, const uint8_t **pcm, size_t *bytes) {
    uint8_t first;
    ssize_t count = read_some(r->fd, &first, 1);
    if (count < 0) return false;
    if (!count) {
        if (r->declared && r->samples != r->declared) return false;
        *pcm = NULL;
        *bytes = 0;
        return true;
    }
    if ((r->declared && r->samples == r->declared) || !reserve(r, 1)) return false;
    r->packet[0] = first;
    size_t n = 1;
    uint8_t state[SCAN_STATE] = {0};
    for (;;) {
        uint64_t used, needed;
        if (!vive_flac_stream_packet(r->packet, n, state, sizeof state, r->channels, r->rate,
                                     r->bps, r->max_block, &used, &needed)) return false;
        if (used) {
            if (used != n) return false;
            break;
        }
        if (needed <= n || needed > SIZE_MAX) return false;
        while (n < needed) {
            size_t step = (size_t)needed - n;
            if (step > READ_CHUNK) step = READ_CHUNK;
            if (!reserve(r, n + step) || !read_exact(r->fd, r->packet + n, step)) return false;
            n += step;
        }
    }
    size_t stride = (size_t)r->channels * (r->bps <= 16 ? 2 : 4);
    size_t capacity = (size_t)r->max_block * stride;
    if (!r->pcm && !(r->pcm = malloc(capacity))) return false;
    uint64_t produced, consumed;
    if (!vive_flac_frame(r->packet, n, r->pcm, capacity, r->channels, r->rate, r->bps,
                         r->max_block, &produced, &consumed) || consumed != n || !produced || produced % stride)
        return false;
    uint64_t samples = produced / stride;
    if (r->declared && samples > r->declared - r->samples) return false;
    r->samples += samples;
    *pcm = r->pcm;
    *bytes = (size_t)produced;
    return true;
}

void flac_reader_close(struct FlacReader *r) {
    free(r->pcm);
    free(r->packet);
}
