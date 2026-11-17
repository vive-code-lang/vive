/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_QSV_CONTROL_H
#define VIVE_HEVC_QSV_CONTROL_H
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_qsv_frame_control(uint64_t job, uint64_t frame, uint64_t wide, uint64_t *nomem);
bool vive_hevc_qsv_open(uint64_t job, uint64_t plugin, uint64_t interval, uint64_t nomem,
                        uint64_t *status);
bool ff_vive_qhc_version(uint64_t job, uint64_t *major, uint64_t *minor);
bool ff_vive_qhc_mastering(uint64_t job, uint64_t *exists, uint64_t *primaries, uint64_t *luminance);
bool ff_vive_qhc_new_master(uint64_t job, uint64_t *ok);
bool ff_vive_qhc_coordinates(uint64_t job, uint64_t index,
                             uint64_t *xn, uint64_t *xd, uint64_t *yn, uint64_t *yd);
bool ff_vive_qhc_store_coordinates(uint64_t job, uint64_t index, uint64_t x, uint64_t y);
bool ff_vive_qhc_luminance(uint64_t job, uint64_t *hn, uint64_t *hd, uint64_t *ln, uint64_t *ld);
bool ff_vive_qhc_append_master(uint64_t job, uint64_t maximum, uint64_t minimum);
bool ff_vive_qhc_light(uint64_t job, uint64_t *exists, uint64_t *cll, uint64_t *fall);
bool ff_vive_qhc_append_light(uint64_t job, uint64_t cll, uint64_t fall, uint64_t *ok);
bool ff_vive_qhc_plugin_list(uint64_t job, uint64_t *nonempty);
bool ff_vive_qhc_warn_conflict(uint64_t job);
bool ff_vive_qhc_software_plugin(uint64_t job, uint64_t *ok);
bool ff_vive_qhc_hardware_plugin(uint64_t job, uint64_t *ok);
bool ff_vive_qhc_controls(uint64_t job, uint64_t interval);
bool ff_vive_qhc_open(uint64_t job, uint64_t *code);
bool ff_vive_qhc_has_vps(uint64_t job, uint64_t *found);
bool ff_vive_qhc_reconstruct(uint64_t job, uint64_t *code);
bool ff_vive_qhc_close(uint64_t job);
#endif
