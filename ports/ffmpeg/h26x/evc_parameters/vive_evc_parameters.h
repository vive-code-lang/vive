/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_PARAMETERS_H
#define VIVE_EVC_PARAMETERS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_evc_ps_capacity(uint64_t picture, uint64_t *slots);
bool vive_evc_ps_read(const uint8_t *src, size_t size, uint64_t pos, uint64_t cap,
                      uint64_t job, uint64_t picture, uint64_t *next, uint64_t *status);
bool vive_evc_ps_close(uint64_t job);
bool ff_vive_evcps_reserve(uint64_t job, uint64_t picture, uint64_t *ok);
bool ff_vive_evcps_discard(uint64_t job);
bool ff_vive_evcps_release(uint64_t job, uint64_t picture, uint64_t id);
bool ff_vive_evcps_install(uint64_t job, uint64_t picture, uint64_t id);
#endif
