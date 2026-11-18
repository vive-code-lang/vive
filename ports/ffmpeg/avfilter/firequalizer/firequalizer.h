/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FIREQUALIZER_H
#define VIVE_FIREQUALIZER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include "fireq_convolution_api.h"
#include "fireq_entries_api.h"
#include "fireq_setup_api.h"
#include "fireq_design_api.h"

bool vfireq_clock(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vfireq_dispose(uint64_t);
bool vfireq_filter(uint64_t, uint64_t, uint64_t *);
bool vfireq_forward(uint64_t, uint64_t, uint64_t *);
bool vfireq_generate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vfireq_options(uint64_t, uint64_t *, uint64_t *);
bool vfireq_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vfireq_remaining(uint64_t, uint64_t);
bool vfireq_request(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vfireq_same(uint64_t, uint64_t, uint64_t *);
bool vfireq_scale_time(uint64_t, uint64_t, uint64_t *);
bool vfireq_silence(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vfireq_skip(uint64_t, uint64_t);
bool vfireq_strdup(uint64_t, uint64_t *);
bool vfireq_update(uint64_t, uint64_t, uint64_t);
bool vive_fireq_command(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fireq_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_fireq_request(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
