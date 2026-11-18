/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ANLMDN_H
#define VIVE_ANLMDN_H
#include "distance.h"

bool vive_anlmdn_slide(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_anlmdn_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_anlmdn_weights(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_anlmdn_output(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_anlmdn_activate(uint64_t, uint64_t, uint64_t *);
bool vive_anlmdn_release(uint64_t);

bool van_backward(uint64_t, uint64_t *);
bool van_consume(uint64_t, uint64_t, uint64_t *);
bool van_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool van_discard(uint64_t);
bool van_forward_status(uint64_t, uint64_t *);
bool van_input_as_output(uint64_t);
bool van_plane_storage(uint64_t, uint64_t, uint64_t);
bool van_queued(uint64_t, uint64_t *);
bool van_ready(uint64_t, uint64_t);
bool van_release_plane(uint64_t, uint64_t);
bool van_send(uint64_t, uint64_t *);
bool van_separate(uint64_t, uint64_t *);
bool van_slice(uint64_t);
bool van_wanted(uint64_t);
bool van_weights(uint64_t, uint64_t);
bool van_writable(uint64_t, uint64_t *);
#endif
