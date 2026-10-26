/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MP3_SPECTRUM_H
#define VIVE_MP3_SPECTRUM_H
#include "stream.h"

/* Caller-owned state for the freestanding Layer III entropy decoder. */
struct Mp3SpectrumReader {
    struct MpaReader raw;
    uint64_t shape, waiting, duration;
    uint64_t file_size, sample, clock, leading, first_discard, last_discard, history_size;
    unsigned history_bank;
    bool seekable, identified, failed;
    uint8_t history[2][511], main[3392], side[128], scales[2][80];
    uint8_t work[1152], staged[4608], published[4608];
};

struct Mp3Spectrum {
    const uint8_t *coefficients;         /* 576 signed LE16 values per row. */
    uint64_t offset, bytes, rows, concealed, channels, rate, sample, pts;
    uint64_t first_sample, samples;     /* Audible interval inside this packet. */
};

/* Zero-initialize the reader and set raw.input, seekable and file_size. The
   input remains caller-owned. True with coefficients=NULL means clean EOF;
   false leaves the output unchanged. The view lasts until the next success. */
bool mp3_spectrum_next(struct Mp3SpectrumReader *reader, struct Mp3Spectrum *frame);
#endif
