/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ASETNSAMPLES_H
#define VIVE_FFMPEG_ASETNSAMPLES_H
#include <stdbool.h>
#include <stdint.h>
#include "vive_link_frames.h"
#include "vive_link_status.h"

bool vive_asetnsamples_tail(uint64_t, uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_asetnsamples_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_asn_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_asn_sample_count(uint64_t, uint64_t *);
bool ff_vive_asn_copy_props(uint64_t, uint64_t, uint64_t *);
bool ff_vive_asn_copy_samples(uint64_t, uint64_t, uint64_t);
bool ff_vive_asn_silence(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_asn_queued_samples(uint64_t, uint64_t *);
bool ff_vive_asn_ready(uint64_t);
#endif
