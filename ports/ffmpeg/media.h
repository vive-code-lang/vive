#ifndef VIVE_MEDIA_H
#define VIVE_MEDIA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef bool Transform(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
Transform vive_decode_mulaw, vive_decode_alaw, vive_encode_mulaw, vive_encode_alaw;
Transform vive_decode_s24be, vive_encode_s24be;
bool vive_decode_ima_wav_block(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ima_wav_pcm_bytes(uint64_t, uint64_t, uint64_t, uint64_t *);
Transform vive_flac_stream_info;
bool vive_flac_total_samples(const uint8_t *, size_t, uint64_t *);
bool vive_flac_frame(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *pcm_bytes, uint64_t *consumed_bytes);
bool vive_wav_demux(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_wav_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

struct Input {
    FILE *file;
    const uint8_t *base;
    size_t size;
};

// Map a regular file. For a pipe, retain its bytes in a temporary file first.
bool map_input(struct Input *input);
bool write_bytes(FILE *file, const void *data, size_t size);
FILE *open_output(FILE *input, const char *path, bool overwrite);
uint32_t info_u32(const uint8_t *p);

#ifdef VIVE_WITH_VIDEO
int image_command(int argc, char **argv);
int video_stream_command(int argc, char **argv);
#endif
#endif
