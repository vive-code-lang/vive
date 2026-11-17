/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LV2_HOST_H
#define VIVE_LV2_HOST_H
#include <stddef.h>
#include "plugin_host_api.h"

VIVE_PLUGIN_API(lv2);
bool vlu_uri_equal(uint64_t h, uint64_t index, uint64_t uri, uint64_t *equal);
bool vlu_uri_grow(uint64_t h, uint64_t count);
bool vlu_uri_save(uint64_t h, uint64_t index, uint64_t uri, uint64_t next);
bool vlu_uri_free(uint64_t h, uint64_t index);
bool vlu_uri_drop(uint64_t h);
bool vlu_new_world(uint64_t h);
bool vlu_plugin_uri(uint64_t h, uint64_t *uri);
bool vlu_discover(uint64_t h, uint64_t uri, uint64_t *ports, uint64_t *present);
bool vlu_error(uint64_t h, uint64_t reason);
bool vlu_make_node(uint64_t h, uint64_t index);
bool vlu_free_node(uint64_t h, uint64_t index);
bool vlu_port(uint64_t h, uint64_t index, uint64_t *port);
bool vlu_class(uint64_t h, uint64_t port, uint64_t kind, uint64_t *yes);
bool vlu_optional(uint64_t h, uint64_t port, uint64_t *yes);
bool vlu_counts(uint64_t h, uint64_t ins, uint64_t outs, uint64_t controls);
bool vlu_input_pad(uint64_t h, uint64_t inputs, uint64_t *status);
bool vlu_features(uint64_t h);
bool vlu_offer_feature(uint64_t h, uint64_t id);
bool vlu_effect_link(uint64_t h, uint64_t *rate);
bool vlu_copy_layout(uint64_t h, uint64_t *rc);
bool vlu_source_link(uint64_t h, uint64_t *rate);
bool vlu_instantiate(uint64_t h, uint64_t rate);
bool vlu_allocate(uint64_t h, uint64_t bank, uint64_t count, uint64_t *present);
bool vlu_free_storage(uint64_t h, uint64_t bank);
bool vlu_allocate_atoms(uint64_t h, uint64_t capacity);
bool vlu_ranges(uint64_t h);
bool vlu_has_feature(uint64_t h, uint64_t node, uint64_t *yes);
bool vlu_block_size(uint64_t h, uint64_t size);
bool vlu_activate(uint64_t h);
bool vlu_deactivate(uint64_t h);
bool vlu_free_instance(uint64_t h);
bool vlu_free_world(uint64_t h);
bool vlu_lookup(uint64_t h, const uint8_t *symbol, size_t length, uint64_t *index);
bool vlu_number(const uint8_t *value, size_t length, uint64_t *bits);
bool vlu_store_control(uint64_t h, uint64_t index, uint64_t bits);
bool vlu_unknown(uint64_t h, const uint8_t *symbol, size_t length);
bool vlu_syntax_error(uint64_t h);
bool vlu_help_header(uint64_t h, uint64_t count);
bool vlu_help_port(uint64_t h, uint64_t i, uint64_t p);
bool vlu_connect_plane(uint64_t h, uint64_t i, uint64_t frame, uint64_t lane);
bool vlu_connect_atom(uint64_t h, uint64_t i, uint64_t input);
bool vlu_connect_control(uint64_t h, uint64_t i);
bool vlu_no_direction(uint64_t h, uint64_t i);
bool vlu_sequences(uint64_t h, uint64_t capacity);
bool vlu_get_audio(uint64_t h, uint64_t count, uint64_t *raw);
bool vlu_copy_props(uint64_t src, uint64_t dst);
bool vlu_free_audio(uint64_t raw);
bool vlu_run(uint64_t h, uint64_t count);
bool vlu_send(uint64_t h, uint64_t frame, uint64_t *status);
bool vlu_request_input(uint64_t h, uint64_t *status);
bool vlu_stamp(uint64_t h, uint64_t raw, uint64_t rate, uint64_t pts, uint64_t next);

bool vive_lv2_close(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_lv2_command(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_lv2_config(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint64_t, uint64_t, uint64_t *);
bool vive_lv2_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lv2_init(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lv2_request(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t *);
bool vive_lv2_uri_index(uint64_t, uint64_t, uint64_t *);
bool vive_lv2_uri_map(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
