/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_POCKETSPHINX_ASR_H
#define VIVE_POCKETSPHINX_ASR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_asr_rate_bits(uint64_t, uint64_t *);
bool vive_asr_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_asr_close(uint64_t);
bool vive_asr_formats(uint64_t, uint64_t, uint64_t *);
bool vive_asr_start(uint64_t);
bool vive_asr_frame(uint64_t, uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);

#define VASR_OPTION(name) bool vasr_add_##name(uint64_t)
VASR_OPTION(logfn);
VASR_OPTION(hmm);
VASR_OPTION(lm);
VASR_OPTION(lmctl);
VASR_OPTION(lmname);
VASR_OPTION(dict);
#undef VASR_OPTION
bool vasr_format_rate(uint64_t, uint64_t *);
bool vasr_add_rate(uint64_t, uint64_t);
bool vasr_parse(uint64_t, uint64_t *);
bool vasr_free_text(uint64_t);
bool vasr_default_search(uint64_t);
bool vasr_decoder(uint64_t, uint64_t *);
bool vasr_install(uint64_t, uint64_t, uint64_t);
bool vasr_detach(uint64_t, uint64_t *, uint64_t *);
bool vasr_free_config(uint64_t);
bool vasr_free_decoder(uint64_t);
bool vasr_s16(uint64_t, uint64_t *);
bool vasr_mono(uint64_t, uint64_t *);
bool vasr_sample_rate(uint64_t, uint64_t, uint64_t *);
bool vasr_begin(uint64_t);
bool vasr_process(uint64_t, const uint8_t *, size_t, uint64_t);
bool vasr_in_speech(uint64_t, uint64_t *);
bool vasr_end(uint64_t);
bool vasr_hypothesis(uint64_t, uint64_t *);
bool vasr_annotate(uint64_t, uint64_t);
bool vasr_mark_speech(uint64_t, uint64_t);
bool vasr_forward(uint64_t, uint64_t, uint64_t *);
#endif
