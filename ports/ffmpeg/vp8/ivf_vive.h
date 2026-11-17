/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IVF_H
#define VIVE_IVF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ivf_input_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_ivf_input_header(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ivf_input_packet(uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_ivf_output_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ivf_output_header(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_ivf_output_packet(uint64_t, uint64_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_ivf_output_trailer(uint64_t, uint8_t *, size_t, uint64_t, uint64_t);

bool ff_vive_ivf_r8(uint64_t, uint64_t *);
bool ff_vive_ivf_skip(uint64_t, uint64_t);
bool ff_vive_ivf_stream(uint64_t, uint64_t *);
bool ff_vive_ivf_fields(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ivf_time(uint64_t, uint64_t, uint64_t);
bool ff_vive_ivf_rate_error(uint64_t);
bool ff_vive_ivf_get(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ivf_publish(uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_ivf_codec_error(uint64_t);
bool ff_vive_ivf_superframe(uint64_t, uint64_t *);
bool ff_vive_ivf_delimiter(uint64_t, uint64_t *);
bool ff_vive_ivf_w8(uint64_t, uint64_t);
bool ff_vive_ivf_write(uint64_t, const uint8_t *, size_t);
bool ff_vive_ivf_tell(uint64_t, uint64_t *);
bool ff_vive_ivf_seek(uint64_t, uint64_t);
bool ff_vive_ivf_record(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
