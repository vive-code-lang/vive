/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SURROUND_H
#define VIVE_FFMPEG_SURROUND_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "surround_setup_abi.h"

bool vsr_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsr_allocate(uint64_t, uint64_t *);
bool vsr_analyze(uint64_t, uint64_t);
bool vsr_lfe_options(uint64_t, uint64_t *, uint64_t *);
bool vsr_window_input(uint64_t, uint64_t, uint64_t);
bool vsr_fft(uint64_t, uint64_t);
bool vsr_spectrum_output(uint64_t, uint64_t);
bool vsr_ifft(uint64_t, uint64_t);
bool vsr_overlap_add(uint64_t, uint64_t, uint64_t);
bool vsr_atan2f(uint64_t, uint64_t, uint64_t *);
bool vsr_cosf(uint64_t, uint64_t *);
bool vsr_downstream(uint64_t, uint64_t *);
bool vsr_fmaxf(uint64_t, uint64_t, uint64_t *);
bool vsr_fminf(uint64_t, uint64_t, uint64_t *);
bool vsr_forward_rows(uint64_t, uint64_t);
bool vsr_free(uint64_t);
bool vsr_hop_size(uint64_t, uint64_t *);
bool vsr_hypotf(uint64_t, uint64_t, uint64_t *);
bool vsr_inverse_rows(uint64_t, uint64_t);
bool vsr_powf(uint64_t, uint64_t, uint64_t *);
bool vsr_properties(uint64_t, uint64_t);
bool vsr_publish(uint64_t, uint64_t, uint64_t);
bool vsr_queued(uint64_t, uint64_t *);
bool vsr_ready(uint64_t);
bool vsr_request(uint64_t);
bool vsr_send(uint64_t, uint64_t, uint64_t *);
bool vsr_sinf(uint64_t, uint64_t *);
bool vsr_sincosf(uint64_t, uint64_t *, uint64_t *);
bool vsr_sqrtf(uint64_t, uint64_t *);
bool vsr_stop(uint64_t, uint64_t);
bool vsr_take(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsr_tanf(uint64_t, uint64_t *);
bool vsr_wanted(uint64_t, uint64_t *);

bool vive_surround_activate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_surround_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_analysis_window(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
    uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_cutoff(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_surround_hop(uint64_t, uint64_t, uint64_t *);
bool vive_surround_synthesis_window(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *,
    size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_window(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *);
bool vive_surround_analyze(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
    const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_surround_synthesize(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
