/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_INTAKE_ABI_H
#define VIVE_FFMPEG_DEMUX_INTAKE_ABI_H
#include "clock_abi.h"

bool vive_demux_intake_buffer(uint64_t, uint64_t, uint64_t *);
bool vive_demux_intake_read(uint64_t, uint64_t, uint64_t *);

bool ff_vive_di_init(uint64_t packet);
bool ff_vive_di_packet(uint64_t packet, uint64_t *index, uint64_t *flags, uint64_t *size);
bool ff_vive_di_valid(uint64_t context, uint64_t index);
bool ff_vive_di_flags(uint64_t context, uint64_t *flags);
bool ff_vive_di_corrupt(uint64_t context, uint64_t packet, uint64_t discard);
bool ff_vive_di_release(uint64_t packet);
bool ff_vive_di_retain(uint64_t packet, uint64_t *status);
bool ff_vive_di_probing(uint64_t stream, uint64_t *request, uint64_t *remaining);
bool ff_vive_di_probe(uint64_t context, uint64_t stream, uint64_t packet, uint64_t *status);
bool ff_vive_di_finished(uint64_t stream);
bool ff_vive_di_head(uint64_t context, uint64_t *packet);
bool ff_vive_di_tail(uint64_t context, uint64_t *packet);
bool ff_vive_di_put(uint64_t context, uint64_t packet, uint64_t *status);
bool ff_vive_di_take(uint64_t context, uint64_t packet);
bool ff_vive_di_budget(uint64_t context, uint64_t *buffered, uint64_t *budget);
bool ff_vive_di_adjust(uint64_t context, uint64_t delta);
bool ff_vive_di_read(uint64_t context, uint64_t packet, uint64_t *status);
bool ff_vive_di_errors(uint64_t *again, uint64_t *redo);
#endif
