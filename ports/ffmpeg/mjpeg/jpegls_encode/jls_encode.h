/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_JLS_ENCODE_H
#define VIVE_JLS_ENCODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "jls_write.h"
#include "jls_packet_vive.h"

bool ff_vive_jls_emit_run(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_jls_emit_interrupt(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_jls_emit_regular(uint64_t, uint64_t, uint64_t);
bool ff_vive_jls_context_bias(uint64_t, uint64_t, uint64_t *);
bool ff_vive_jls_encode_component(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_jls_prepare_encode(uint64_t, uint64_t);
bool ff_vive_jls_release_encode(uint64_t);
bool ff_vive_jls_finish_encode(uint64_t, uint64_t *);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_jls_encode_line(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_jls_encode_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_jls_encode_image(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
