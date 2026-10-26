/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FLAC_STREAM_H
#define VIVE_FLAC_STREAM_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

struct FlacReader {
    uint64_t channels, rate, bps, max_block, declared, mask, samples;
    int fd;
    uint8_t *packet, *pcm;
    size_t capacity;
};

/* The caller owns the freshly positioned file or pipe. Open consumes only
   its metadata and leaves the result untouched on failure. */
bool flac_reader_open(struct FlacReader *reader, FILE *input);

/* The borrowed S16LE (bps <= 16) or S32LE frame remains valid until the
   next pull or close. True with zero bytes means clean physical EOF. False
   is terminal and leaves both outputs untouched. To hand a known-length
   stream to a subsequent reader, stop when samples reaches declared > 0. */
bool flac_reader_frame(struct FlacReader *reader, const uint8_t **pcm, size_t *bytes);
void flac_reader_close(struct FlacReader *reader);
#endif
