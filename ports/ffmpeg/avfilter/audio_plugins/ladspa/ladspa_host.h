/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LADSPA_HOST_H
#define VIVE_LADSPA_HOST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "plugin_host_api.h"
#include "ladspa_registry_api.h"

VIVE_PLUGIN_API(ladspa);

bool vive_ladspa_filter(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_request(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_shift_plane(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_ladspa_connect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t *);
bool vive_ladspa_config_output(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool vlad_alloc_handles(uint64_t, uint64_t);
bool vlad_ask(uint64_t, uint64_t *);
bool vlad_bind_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_control(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_copy_format(uint64_t);
bool vlad_copy_layout(uint64_t, uint64_t *);
bool vlad_copy_props(uint64_t, uint64_t, uint64_t);
bool vlad_find_latency(uint64_t, uint64_t *);
bool vlad_frame(uint64_t, uint64_t, uint64_t *);
bool vlad_frame_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                      uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vlad_free(uint64_t);
bool vlad_input_silence(uint64_t, uint64_t, uint64_t *);
bool vlad_instantiate(uint64_t, uint64_t, uint64_t);
bool vlad_log_handles(uint64_t, uint64_t);
bool vlad_log_instantiate(uint64_t);
bool vlad_output_clock(uint64_t, uint64_t);
bool vlad_output_info(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                      uint64_t *, uint64_t *, uint64_t *);
bool vlad_padding(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_recall(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vlad_remember(uint64_t, uint64_t, uint64_t *);
bool vlad_report_control(uint64_t, uint64_t, uint64_t);
bool vlad_request_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vlad_run(uint64_t, uint64_t, uint64_t);
bool vlad_send(uint64_t, uint64_t, uint64_t *);
bool vlad_set_latency(uint64_t, uint64_t);
bool vlad_set_trim(uint64_t, uint64_t);
bool vlad_shift(uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_size(uint64_t, uint64_t);
bool vlad_source_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_stamp(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vlad_start(uint64_t, uint64_t);
bool vlad_trim(uint64_t, uint64_t *);
#endif
