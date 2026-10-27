#ifndef VIVE_WAV_STREAM_H
#define VIVE_WAV_STREAM_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

struct WaveTags;
struct WaveStreamInfo { uint64_t tag, channels, rate, align, mask; };

struct WaveSink {
    FILE *file;
    unsigned codec, gain;
    struct WaveTags *tags;
    bool (*begin)(void *, const struct WaveStreamInfo *);
    void *context;
};

bool wav_stream_needed(FILE *input);
bool wav_stream_audio(FILE *input, const struct WaveSink *sink, struct WaveStreamInfo *info);

bool wav_strict_stream_audio(FILE *input, FILE *output, unsigned to, struct WaveStreamInfo *info);

#endif
