/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SOFALIZER_H
#define VIVE_FFMPEG_SOFALIZER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sofalizer_above(uint64_t, uint64_t *);
bool vive_sofalizer_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sofalizer_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sofalizer_frequency(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
    size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sofalizer_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_sofalizer_ir(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t);
bool vive_sofalizer_measurement(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
    size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sofalizer_overrides(uint8_t *, size_t, uint64_t);
bool vive_sofalizer_time(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *,
    size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t
    *);
bool vso_allocate(uint64_t, uint64_t, uint64_t *);
bool vso_begin(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vso_cartesian(uint64_t);
bool vso_channel(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vso_check(uint64_t, uint64_t *);
bool vso_clipping(uint64_t, uint64_t, uint64_t);
bool vso_close_output(uint64_t, uint64_t, uint64_t);
bool vso_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vso_expf(uint64_t, uint64_t *);
bool vso_fir(uint64_t);
bool vso_forward(uint64_t, uint64_t, uint64_t *);
bool vso_frequency_jobs(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vso_input_status(uint64_t, uint64_t *, uint64_t *);
bool vso_interpolated(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vso_locate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vso_lookup_init(uint64_t);
bool vso_measured(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vso_minimum_phase(uint64_t);
bool vso_neighbors(uint64_t);
bool vso_normalize(uint64_t);
bool vso_open(uint64_t, uint64_t *);
bool vso_output_status(uint64_t, uint64_t *);
bool vso_parse_layout(uint64_t);
bool vso_planar_sample(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vso_rate(uint64_t, uint64_t *);
bool vso_record_delay(uint64_t, uint64_t, uint64_t, uint64_t);
bool vso_release(uint64_t);
bool vso_report(uint64_t, uint64_t);
bool vso_request(uint64_t);
bool vso_response(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vso_response_fft(uint64_t, uint64_t, uint64_t);
bool vso_set_speaker(uint64_t, uint64_t, uint64_t, uint64_t);
bool vso_speaker_fields(uint64_t, const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vso_stop_input(uint64_t, uint64_t);
bool vso_storage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vso_time_jobs(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vso_transform(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vso_wanted(uint64_t, uint64_t *);
#endif
