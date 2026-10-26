#ifndef VIVE_WAV_STREAM_H
#define VIVE_WAV_STREAM_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

struct WaveStreamInfo { uint64_t tag, channels, rate, align, mask; };

bool wav_stream_needed(FILE *input);
bool wav_stream_audio(FILE *input, FILE *output, unsigned to, struct WaveStreamInfo *info);

bool wav_strict_stream_audio(FILE *input, FILE *output, unsigned to, struct WaveStreamInfo *info);

#endif
