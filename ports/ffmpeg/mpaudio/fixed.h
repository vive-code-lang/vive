/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MP3_FIXED_H
#define VIVE_MP3_FIXED_H
#include "spectrum.h"

struct Mp3FixedReader {
    struct Mp3SpectrumReader spectra;
    uint64_t synth_offset[2], dither, trimmed_packets;
    unsigned pcm_bank;
    bool failed;
    uint8_t exponents[1152], dequant[2304], hybrid[2][2304], transform[792];
    uint8_t overlap[2][2304], subband[2][4608], ring[2][4096], synth[128], pcm[2][4608];
};
struct Mp3Pcm {
    const uint8_t *data; /* Interleaved signed little-endian 16-bit PCM. */
    uint64_t bytes, samples, channels, rate, pts, packet_offset;
};

/* The caller owns input and the reader. Set size_known only for a source
   with a known physical length; zero-length and streams have distinct meaning. */
void mp3_fixed_init(struct Mp3FixedReader *r, FILE *input, bool size_known, uint64_t size);
/* A returned frame is borrowed until the next successful pull. Clean EOF
   returns true with data=NULL; terminal error leaves frame unchanged. */
bool mp3_fixed_next(struct Mp3FixedReader *r, struct Mp3Pcm *frame);
/* Write the admitted first frame and the following frames, fixing the raw
   channel layout at first output just like FFmpeg. */
bool mp3_fixed_write(struct Mp3FixedReader *r, const struct Mp3Pcm *first, FILE *output);
#endif
