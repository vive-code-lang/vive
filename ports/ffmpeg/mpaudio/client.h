/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_CLIENT_H
#define VIVE_MPAUDIO_CLIENT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "formats.h"

struct MpaClient;
struct AVBufferRef;

struct MpaTimeline {
    int numerator, denominator;
    int64_t start, duration;  /* Stream ticks; INT64_MIN means unknown. */
};

struct MpaPacket {
    int64_t position, pts, dts, duration;
    int size;
    uint32_t skip, discard;
};

struct MpaFrame {
    const uint8_t *data;
    size_t bytes;
    int samples, channels, rate;
    int64_t pts, dts, duration;  /* In the stream time base. */
    struct AVBufferRef *owner;
};

/* Borrow a freshly opened file descriptor. A false seekable flag selects
   stdin/pipe semantics even for redirected regular files. Returns 0 or a
   negative FFmpeg error. The caller owns input on every path. */
int mpa_client_open(struct MpaClient **out, FILE *input, bool seekable,
                    enum MpaDecoder decoder, enum MpaOutput output);
const char *mpa_client_route(const struct MpaClient *c);
const char *mpa_client_decoder(const struct MpaClient *c);
struct MpaTimeline mpa_client_timeline(const struct MpaClient *c);
void mpa_client_observe(struct MpaClient *c, void (*on_packet)(void *, const struct MpaPacket *),
                        void *opaque);

/* 1 transfers a frame, 0 is EOF, negative is a terminal error. On EOF or
   error out is untouched. Release each transferred frame after its last use;
   its PCM remains live across pulls and even after closing the client. */
int mpa_client_next(struct MpaClient *c, struct MpaFrame *out);
void mpa_client_frame_release(struct MpaFrame *frame);
/* Write and release a transferred frame on success or failure. */
int mpa_client_frame_write(struct MpaFrame *frame, FILE *output);
/* Drain presented frames to an already-open raw output. The caller retains
   the stream and its existing overwrite/alias policy. Returns 0 or an error. */
int mpa_client_write(struct MpaClient *c, FILE *output);
void mpa_client_close(struct MpaClient **c);

#endif
