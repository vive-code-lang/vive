/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_SPELLING_API_H
#define VIVE_AV1_SYNTAX_SPELLING_API_H
#include "cbs_instance.h"
#define AV1_SYNTAX_STATE VIVE_CBS_HOST(av1_syntax_state)
bool AV1_SYNTAX_STATE(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#define AV1_SYNTAX_UPDATE VIVE_CBS_HOST(av1_syntax_update)
bool AV1_SYNTAX_UPDATE(uint64_t, uint64_t, uint64_t);
#define AV1_SYNTAX_SEQUENCE_CHILD VIVE_CBS_HOST(av1_syntax_sequence_child)
bool AV1_SYNTAX_SEQUENCE_CHILD(uint64_t, uint64_t);
#define AV1_SYNTAX_ALIGN VIVE_CBS_HOST(av1_syntax_align)
bool AV1_SYNTAX_ALIGN(uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_syntax_obu_header)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_trailing_bits)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_byte_alignment)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_color_config)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_timing_info)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_decoder_model_info)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_sequence_header_obu)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_temporal_delimiter_obu)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_quantization_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_delta_q_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_delta_lf_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_cdef_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_lr_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_read_tx_mode)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_frame_reference_mode)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_global_motion_param)(uint64_t, uint64_t, uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_global_motion_params)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_film_grain_params)(uint64_t);
#endif
