/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_PREDICTION_H
#define VIVE_AVC_CABAC_PREDICTION_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_prediction(uint64_t job, uint64_t type, uint64_t parts, uint64_t transform,
                               uint64_t lists, uint64_t ref0, uint64_t ref1, uint64_t mbaff,
                               uint64_t slice, uint64_t direct8, uint64_t chroma,
                               uint64_t *new_type, uint64_t *new_transform);
bool vive_avc_prediction_bytes(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_prediction_vectors(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
bool ff_vive_avcp_prepare(uint64_t, uint64_t);
bool ff_vive_avcp_intra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcp_direct(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcp_read_sub(uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcp_save_sub(uint64_t, uint64_t, uint64_t);
bool ff_vive_avcp_load_subs(uint64_t, uint64_t *);
bool ff_vive_avcp_read_ref(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcp_bad_ref(uint64_t, uint64_t, uint64_t);
bool ff_vive_avcp_fill_refs(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avcp_ref_at(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_avcp_fill_direct(uint64_t, uint64_t, uint64_t);
bool ff_vive_avcp_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcp_predict_horizontal(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcp_predict_vertical(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcp_differences(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcp_read_delta(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_avcp_bad_delta(uint64_t);
bool ff_vive_avcp_fill_vectors(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_avcp_publish(uint64_t, uint64_t);
#endif
