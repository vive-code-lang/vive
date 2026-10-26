/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_STREAM_H
#define VIVE_MPAUDIO_STREAM_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* The largest non-free MPEG audio frame is a padded Layer II packet at
   8 kHz, 160 kbit/s. The caller owns the input stream and this storage. */
struct MpaReader {
    FILE *input;
    uint64_t offset;
    bool failed, trailer, allow_short_audio;
    uint8_t packet[2881], info[48];
};

/* Zero-initialize the reader and set input. Each successful pull borrows one
   complete physical packet until the next call, or returns NULL/0 at EOF.
   Set allow_short_audio to expose a terminal short audio packet like the
   FFmpeg raw parser. Tags still require their full length. On refusal the
   three outputs retain their old values. */
bool mpa_reader_next(struct MpaReader *reader, const uint8_t **packet,
                     size_t *bytes, uint64_t *offset);
#endif
