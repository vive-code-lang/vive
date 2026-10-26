/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_OGG_STREAM_H
#define VIVE_OGG_STREAM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

enum OggFlacOutput { OGG_NATIVE_FLAC, OGG_PCM };
/* The callback borrows a complete encoded audio frame until it returns.
   Its page granule is UINT64_MAX unless this is the page's last completion. */
typedef bool (*OggFrame)(void *, uint32_t serial, uint64_t pts, uint64_t duration,
                         uint64_t page_granule, const uint8_t *frame, size_t bytes);
typedef bool (*OggPcm)(void *, const uint8_t *pcm, size_t bytes);

enum OggMap { OGG_AUTO_AUDIO, OGG_AUDIO_INDEX, OGG_STREAM_INDEX };
enum OggAdmission { OGG_ADMITTED, OGG_MISSING_STREAM, OGG_UNSUPPORTED_STREAM, OGG_INVALID_INPUT };
struct OggSelected {
    uint64_t stream_index, audio_index, serial, channels, rate, bits;
};
struct OggReader;
/* Reads the initial physical BOS group once, even from a pipe. On success
   the reader and selected metadata are published together. Caller retains
   the input FILE and must release a successful reader with ogg_flac_close. */
enum OggAdmission ogg_flac_open(FILE *input, enum OggMap mode, uint64_t index, bool strict,
                                struct OggReader **reader, struct OggSelected *selected);
bool ogg_flac_read(struct OggReader *reader, FILE *output, enum OggFlacOutput format,
                   OggFrame observe, OggPcm samples, void *opaque);
void ogg_flac_close(struct OggReader *reader);

/* Select the zero-based FLAC stream among BOS pages. With output=NULL,
   only the observer receives packets. PCM is interleaved S16LE for up
   to 16 bits or S32LE above 16 bits, both left-aligned. */
bool ogg_flac_demux(FILE *input, FILE *output, uint64_t track, bool strict,
                    enum OggFlacOutput format, OggFrame observe, void *opaque);
/* Repacketize native FLAC with a Vorbis comment and a one-second target
   page duration. A packet may span multiple pages. */
bool ogg_flac_mux(FILE *input, FILE *output, uint32_t serial);
/* Write every BOS page first, then interleave independent streams by each
   frame's ending sample and sample rate. Inputs and output may all be pipes. */
bool ogg_flac_mux_many(FILE *const inputs[], size_t count, FILE *output, uint32_t first_serial);
/* Zero disables the duration threshold. A value of one microsecond gives
   low-latency, one-frame pages for normal FLAC sample rates. */
bool ogg_flac_mux_duration(FILE *const inputs[], size_t count, FILE *output,
                           uint32_t first_serial, uint64_t page_duration_us);
bool ogg_flac_mux_command(FILE *const inputs[], size_t count, FILE *output,
                          uint32_t first_serial, uint64_t page_duration_us, bool bitexact);
#endif
