/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_FILTER_H
#define VIVE_LCEVC_FILTER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_lf_create(uint64_t);
bool ff_vive_lf_log_level(uint64_t);
bool ff_vive_lf_events(uint64_t);
bool ff_vive_lf_callback(uint64_t);
bool ff_vive_lf_start(uint64_t);
bool ff_vive_lf_synchronize(uint64_t);
bool ff_vive_lf_destroy(uint64_t);
bool ff_vive_lf_receive_base(uint64_t);
bool ff_vive_lf_reclaim_base(uint64_t);
bool ff_vive_lf_release_picture(uint64_t);
bool ff_vive_lf_release_base(uint64_t);
bool ff_vive_lf_clear_pending(uint64_t);
bool ff_vive_lf_downstream(uint64_t, uint64_t *);
bool ff_vive_lf_stop_input(uint64_t, uint64_t);
bool ff_vive_lf_take(uint64_t, uint64_t *);
bool ff_vive_lf_retry(uint64_t, uint64_t);
bool ff_vive_lf_drop_input(uint64_t);
bool ff_vive_lf_ack(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lf_end(uint64_t, uint64_t, uint64_t);
bool ff_vive_lf_wanted(uint64_t, uint64_t *);
bool ff_vive_lf_request(uint64_t);
bool ff_vive_lf_input_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lf_link_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lf_update_input(uint64_t, uint64_t, uint64_t);
bool ff_vive_lf_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lf_desc(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_lf_input_props(uint64_t);
bool ff_vive_lf_plane(uint64_t, uint64_t, uint64_t);
bool ff_vive_lf_alloc_picture(uint64_t, uint64_t);
bool ff_vive_lf_has_enhancement(uint64_t, uint64_t *);
bool ff_vive_lf_enhance(uint64_t, uint64_t *);
bool ff_vive_lf_user_data(uint64_t);
bool ff_vive_lf_send_base(uint64_t, uint64_t *);
bool ff_vive_lf_need_destination(uint64_t);
bool ff_vive_lf_alloc_output(uint64_t);
bool ff_vive_lf_drop_output(uint64_t);
bool ff_vive_lf_send_output(uint64_t, uint64_t *);
bool ff_vive_lf_hold_output(uint64_t);
bool ff_vive_lf_receive_output(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_lf_claim(uint64_t);
bool ff_vive_lf_copy_props(uint64_t, uint64_t *);
bool ff_vive_lf_remove_data(uint64_t);
bool ff_vive_lf_output_desc(uint64_t);
bool ff_vive_lf_output_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lf_publish_desc(uint64_t, uint64_t, uint64_t);
bool ff_vive_lf_deliver(uint64_t, uint64_t *);

bool vive_lcevf_geometry(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_lcevf_open(uint64_t);
bool vive_lcevf_close(uint64_t, uint64_t, uint64_t);
bool vive_lcevf_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t *);
bool vive_lcevf_log_text(const uint8_t *, size_t, uint64_t *);
#endif
