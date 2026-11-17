/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BSF_TOOLS_H
#define VIVE_BSF_TOOLS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_bsf_showinfo(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_show_packet(uint64_t, uint64_t, uint64_t);
bool vive_bsf_noise_init(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_bsf_noise_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *);
bool vive_bsf_noise_read(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_bsf_noise_write(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_noise_parse(uint64_t, uint64_t);
bool ff_vive_noise_wrapped(uint64_t);
bool ff_vive_noise_prefer_expression(uint64_t);
bool ff_vive_noise_variables(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_noise_evaluate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_noise_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_noise_discard(uint64_t);
bool ff_vive_noise_writable(uint64_t);
bool ff_vive_noise_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_noise_write(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
