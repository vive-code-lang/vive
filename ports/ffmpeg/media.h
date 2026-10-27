#ifndef VIVE_MEDIA_H
#define VIVE_MEDIA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef bool Transform(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
Transform vive_decode_mulaw, vive_decode_alaw, vive_encode_mulaw, vive_encode_alaw;
Transform vive_decode_s24be, vive_encode_s24be;
bool vive_volume_s16le(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_decode_ima_wav_block(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ima_wav_pcm_bytes(uint64_t, uint64_t, uint64_t, uint64_t *);
Transform vive_flac_stream_info;
bool vive_flac_channel_mask(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_flac_total_samples(const uint8_t *, size_t, uint64_t *);
bool vive_flac_frame(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t *pcm_bytes, uint64_t *consumed_bytes);
bool vive_wav_demux(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_wav_ffmpeg_audio_info(const uint8_t *, size_t, uint64_t *tag, uint64_t *channels,
                                uint64_t *rate, uint64_t *align, uint64_t *mask,
                                uint64_t *offset, uint64_t *audio_bytes, uint64_t *big_endian);
bool vive_wav_cli_header(uint8_t *, size_t, uint64_t mode, uint64_t tag, uint64_t channels,
                         uint64_t rate, uint64_t bits, uint64_t mask, uint64_t bytes, uint64_t *written);
bool vive_wav_ffmpeg_pad(uint64_t bytes, uint64_t *pad);
bool vive_wav_pcm_convert(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_header_bits(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_header_layout(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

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

enum { PCM = 1, ALAW = 6, MULAW = 7, WAV = 8, IMA_WAV = 17, FLAC = 256, S24BE, S32LE, U8, S24LE };
unsigned wav_source_format(unsigned wire_tag, unsigned channels, unsigned align);
enum { VOLUME_UNITY = 256 };
bool audio_gain_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n, unsigned gain);
bool audio_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n);
bool audio_ima_packets(FILE *output, unsigned to, const uint8_t *src, size_t len,
                       uint32_t align, unsigned channels);
#include "wav_stream.h"

#ifdef VIVE_WITH_VIDEO
int image_command(int argc, char **argv);
int video_stream_command(int argc, char **argv);
#endif
#ifdef VIVE_WITH_TRANSCODE
bool transcode_requested(int argc, char **argv);
int transcode_command(int argc, char **argv);
#endif
#endif
