/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_COMPONENTS_API_H
#define VIVE_FFPROBE_COMPONENTS_API_H
#include "output_api.h"

bool vive_ffprobe_component_report(uint64_t out, uint64_t group, uint64_t kind, uint64_t section, uint64_t buffer);
bool ff_vive_component_ambisonics(uint64_t, uint64_t *);
bool ff_vive_component_annotation(uint64_t, uint64_t, uint64_t);
bool ff_vive_component_audio_element(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_child(uint64_t, uint64_t *);
bool ff_vive_component_close(uint64_t);
bool ff_vive_component_definition(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_demix(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_component_element_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_gain(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_grid(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_labeled(uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vive_component_layer(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_component_layer_gain(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_layout_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_layout_text(uint64_t, const uint8_t *, size_t, uint64_t);
bool ff_vive_component_matrix_ratio(uint64_t, uint64_t, uint64_t);
bool ff_vive_component_matrix_size(uint64_t, uint64_t *);
bool ff_vive_component_matrix_space(uint64_t);
bool ff_vive_component_matrix_start(uint64_t);
bool ff_vive_component_matrix_text(uint64_t, uint64_t *);
bool ff_vive_component_matrix_value(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_component_next_annotation(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_offset(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_component_open(uint64_t, uint64_t, uint64_t);
bool ff_vive_component_presentation(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_component_recon(uint64_t, uint64_t *);
bool ff_vive_component_subblock(uint64_t, uint64_t, uint64_t *);
bool ff_vive_component_submix_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_component_submix_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
