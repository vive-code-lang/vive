/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OPT_PARSE_VALUES_H
#define VIVE_OPT_PARSE_VALUES_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_ff_optparse_assign(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            const uint8_t *, size_t, uint64_t *);
bool vive_ff_optparse_set(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_optparse_resolve(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_optparse_resolved(uint64_t, uint64_t *);
bool ff_vive_optparse_array(uint64_t, uint64_t *);
bool vive_ff_optparse_keyword(const uint8_t *, size_t, uint64_t *);
bool ff_vive_optparse_addresses(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_optparse_integer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_optparse_format(uint64_t, uint64_t, uint64_t *);
bool ff_vive_optparse_image(uint64_t, uint64_t *);
bool ff_vive_optparse_rate(uint64_t, uint64_t, uint64_t *);
bool ff_vive_optparse_write_rate(uint64_t, uint64_t *);
bool ff_vive_optparse_color(uint64_t, uint64_t *);
bool ff_vive_optparse_time(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_optparse_zero_image(uint64_t);
bool ff_vive_optparse_store32(uint64_t, uint64_t);
bool ff_vive_optparse_store64(uint64_t, uint64_t);
bool ff_vive_optparse_layout_span(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_optparse_layout_clear(uint64_t);
bool ff_vive_optparse_layout_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_optparse_layout_move(uint64_t, uint64_t);
bool ff_vive_optparse_report(uint64_t, uint64_t);
bool ff_vive_optparse_report_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_optparse_report_duration(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_optparse_words(uint64_t, uint64_t *);
bool ff_vive_optparse_string(uint64_t, uint64_t *);
bool ff_vive_optparse_binary(uint64_t, uint64_t *);
bool ff_vive_optparse_dictionary(uint64_t, uint64_t *);
#endif
