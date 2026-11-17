/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ALSA_PCM_H
#define VIVE_ALSA_PCM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_alsa_output_clock(uint64_t, uint64_t);
bool ff_alsa_output_connect(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_alsa_output_meta(uint64_t, uint64_t);
bool ff_alsa_output_planar(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_output_position(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_alsa_output_recover(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_output_release(uint64_t);
bool ff_alsa_output_reorder(uint64_t, uint64_t, uint64_t);
bool ff_alsa_output_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_alsa_output_shape(uint64_t, uint64_t *, uint64_t *);
bool ff_alsa_output_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_alsa_output_storage(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_output_uncoded(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_vallocate(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_vclock(uint64_t, uint64_t *);
bool ff_alsa_vconnect(uint64_t, uint64_t *, uint64_t *);
bool ff_alsa_vlength(uint64_t, uint64_t);
bool ff_alsa_vmeta(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_alsa_vpublish(uint64_t, uint64_t, uint64_t);
bool ff_alsa_vread(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_alsa_vrecover(uint64_t, uint64_t, uint64_t *);
bool ff_alsa_vrelease(uint64_t);
bool ff_alsa_vreset(uint64_t);
bool ff_alsa_vshape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_alsa_vstream(uint64_t, uint64_t *);
bool vive_alsa_capture_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_alsa_capture_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_alsa_output_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_alsa_output_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_alsa_output_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_alsa_output_timestamp(uint64_t x0, uint64_t *result0, uint64_t *result1);
bool vive_alsa_period(uint64_t x0, uint64_t x1, uint64_t *result);
#endif
