/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_SPECTRAL_DYNAMICS_H
#define VIVE_FFMPEG_SPECTRAL_DYNAMICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_adrc_activate(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_adrc_command(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_adrc_destroy(uint64_t, uint64_t);
bool vive_adrc_plan(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_adrc_prepare(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_adrc_rate(uint64_t, uint64_t, uint64_t *);
bool vive_adrc_reconstruct(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_adrc_setup(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_adrc_slice(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_adrc_spectrum(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_adrc_window(uint8_t *, size_t, uint64_t);
bool vsd_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vsd_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsd_buffers(uint64_t, uint64_t, uint64_t);
bool vsd_capture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsd_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsd_downstream(uint64_t, uint64_t *);
bool vsd_execute(uint64_t, uint64_t);
bool vsd_finish(uint64_t, uint64_t, uint64_t);
bool vsd_free_all(uint64_t);
bool vsd_free_channel(uint64_t, uint64_t);
bool vsd_free_transfer(uint64_t);
bool vsd_initial(uint64_t, uint64_t *);
bool vsd_install_transfer(uint64_t, uint64_t);
bool vsd_option(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsd_parse(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsd_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsd_prepare(uint64_t, uint64_t);
bool vsd_queued(uint64_t, uint64_t *);
bool vsd_ready(uint64_t);
bool vsd_reconstruct(uint64_t, uint64_t);
bool vsd_release(uint64_t);
bool vsd_request(uint64_t);
bool vsd_select(uint64_t, uint64_t, uint64_t *);
bool vsd_send(uint64_t, uint64_t, uint64_t *);
bool vsd_spectrum(uint64_t, uint64_t);
bool vsd_stop(uint64_t, uint64_t);
bool vsd_store_plan(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsd_target(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vsd_transform(uint64_t, uint64_t, uint64_t);
bool vsd_wanted(uint64_t, uint64_t *);
bool vsd_window(uint64_t);
#endif
