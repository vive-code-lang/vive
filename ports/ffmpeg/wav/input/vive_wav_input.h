/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAV_INPUT_H
#define VIVE_WAV_INPUT_H
#include <stdbool.h>
#include <stdint.h>
bool vive_wav_input_probe(uint64_t codec, uint64_t pcm16, uint64_t extension, uint64_t previous,
                          uint64_t packets, uint64_t *request, uint64_t *count);
bool vive_wav_input_max(uint64_t parameters, uint64_t current, uint64_t *result);
bool vive_wav_input_spdif(uint64_t context, uint64_t enabled, uint64_t tag, uint64_t threshold,
                          uint64_t padding, uint64_t no_memory, uint64_t *status);

bool ff_vive_wav_default_size(uint64_t par, uint64_t *size);
bool ff_vive_wav_seekback(uint64_t context, uint64_t size, uint64_t *status);
bool ff_vive_wav_probe_alloc(uint64_t context, uint64_t size, uint64_t padding, uint64_t *buffer, uint64_t *saved);
bool ff_vive_wav_probe_read(uint64_t context, uint64_t buffer, uint64_t size, uint64_t *status);
bool ff_vive_wav_probe_codec(uint64_t buffer, uint64_t size, uint64_t *status, uint64_t *codec);
bool ff_vive_wav_probe_publish(uint64_t context, uint64_t codec);
bool ff_vive_wav_probe_restore(uint64_t context, uint64_t saved, uint64_t buffer);
#endif
