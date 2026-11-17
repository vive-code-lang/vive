/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ENHANCEMENT_STREAMS_H
#define VIVE_ENHANCEMENT_STREAMS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_enh_dovi_hevc(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_enh_dovi_av1(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_enh_dovi_config(uint64_t, uint64_t, uint64_t);
bool ff_vive_dovi_remove_config(uint64_t);
bool ff_vive_dovi_load_config(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dovi_synthesize(uint64_t);
bool ff_vive_dovi_install_config(uint64_t);
bool ff_vive_dovi_reject_config(uint64_t, uint64_t);
bool ff_vive_dovi_unit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dovi_metadata_type(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dovi_t35(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dovi_provider(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dovi_delete(uint64_t, uint64_t);
bool ff_vive_dovi_hevc_source(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dovi_av1_source(uint64_t, uint64_t);
bool ff_vive_dovi_parse(uint64_t);
bool ff_vive_dovi_metadata(uint64_t, uint64_t *);
bool ff_vive_dovi_generate(uint64_t, uint64_t);
bool ff_vive_dovi_reset_decoder(uint64_t);
bool ff_vive_dovi_reset_encoder(uint64_t);
bool ff_vive_dovi_rewrite_hevc(uint64_t, uint64_t);
bool ff_vive_dovi_rewrite_av1(uint64_t);
bool ff_vive_dovi_length(uint64_t, uint64_t *);

bool vive_enh_lcevc_fragment(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lcevc_position(uint64_t, uint64_t *);
bool ff_vive_lcevc_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lcevc_delete(uint64_t);

bool vive_enh_media100(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#endif
