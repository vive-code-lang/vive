/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFV1_SYNTAX_H
#define VIVE_FFV1_SYNTAX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_ff1_alloc(uint64_t, uint64_t *);
bool ff_vive_ff1_bad_crc(uint64_t, uint64_t);
bool ff_vive_ff1_bit(uint64_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_ff1_coder(uint64_t, uint64_t);
bool ff_vive_ff1_combined(uint64_t, uint64_t);
bool ff_vive_ff1_crc_reference(uint64_t, uint64_t *);
bool ff_vive_ff1_ec(uint64_t, uint64_t);
bool ff_vive_ff1_float(uint64_t, uint64_t);
bool ff_vive_ff1_format(uint64_t, uint64_t *);
bool ff_vive_ff1_intra(uint64_t, uint64_t);
bool ff_vive_ff1_micro(uint64_t, uint64_t);
bool ff_vive_ff1_note(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ff1_old_layout(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ff1_read_table(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ff1_report(uint64_t, uint64_t);
bool ff_vive_ff1_set_initial(uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t);
bool ff_vive_ff1_set_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ff1_set_reference(uint64_t, uint64_t);
bool ff_vive_ff1_slices(uint64_t, uint64_t, uint64_t);
bool ff_vive_ff1_tables(uint64_t, uint64_t);
bool ff_vive_ff1_transition_table(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_ff1_trim(uint64_t, uint64_t);
bool ff_vive_ff1_version(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ff1_symbol(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff1_quantizer(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff1_extra(uint64_t, uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff1_frame(uint64_t, uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_ff1_transitions(uint64_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_ff1_initial_values(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_ff1_pixel_format(uint64_t space, uint64_t depth, uint64_t chroma, uint64_t hshift, uint64_t vshift,
                           uint64_t alpha, uint64_t flt, uint64_t had_format, uint64_t packed, uint64_t wide,
                           uint64_t *selection, uint64_t *packed_out, uint64_t *wide_out, uint64_t *diagnostic);
#endif
#endif
