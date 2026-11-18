/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_ENCODE_DEVICE_H
#define VIVE_VP9_ENCODE_DEVICE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vp9_va_quantizers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                            uint64_t *, uint64_t *);
bool vive_vp9_va_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vp9_va_sequence(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                          uint64_t *, uint64_t *);
bool vive_vp9_va_encode_picture(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                                uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_qsv_setup(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *);
bool vive_vp9_qsv_readback(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_qsv_initial_extensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_qsv_encoded_picture(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vp9_qsv_query(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vp9_qsv_accept(uint64_t, uint64_t);
#endif
