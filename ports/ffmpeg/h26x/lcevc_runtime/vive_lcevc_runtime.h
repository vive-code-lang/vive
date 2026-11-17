/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_RUNTIME_H
#define VIVE_LCEVC_RUNTIME_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_lcr_alloc_context(uint64_t);
bool ff_vive_lcr_alloc_fragment(uint64_t);
bool ff_vive_lcr_base_props(uint64_t);
bool ff_vive_lcr_clear_context(uint64_t);
bool ff_vive_lcr_clone(uint64_t);
bool ff_vive_lcr_close_cbs(uint64_t);
bool ff_vive_lcr_configuration(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lcr_dimensions(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcr_decoder(uint64_t);
bool ff_vive_lcr_describe(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcr_destroy(uint64_t);
bool ff_vive_lcr_drop_context(uint64_t);
bool ff_vive_lcr_drop_frame(uint64_t);
bool ff_vive_lcr_enhancement(uint64_t);
bool ff_vive_lcr_finish_pending(uint64_t);
bool ff_vive_lcr_free_clone(uint64_t);
bool ff_vive_lcr_free_fragment(uint64_t);
bool ff_vive_lcr_free_frame_job(uint64_t);
bool ff_vive_lcr_free_picture(uint64_t);
bool ff_vive_lcr_get_clone(uint64_t);
bool ff_vive_lcr_initialize(uint64_t);
bool ff_vive_lcr_initialized(uint64_t);
bool ff_vive_lcr_log_events(uint64_t);
bool ff_vive_lcr_log_level(uint64_t, uint64_t);
bool ff_vive_lcr_move_output(uint64_t, uint64_t, uint64_t);
bool ff_vive_lcr_open_cbs(uint64_t, uint64_t *);
bool ff_vive_lcr_output_desc(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lcr_parse_error(uint64_t);
bool ff_vive_lcr_picture(uint64_t);
bool ff_vive_lcr_plane(uint64_t, uint64_t);
bool ff_vive_lcr_publish(uint64_t);
bool ff_vive_lcr_read_fragment(uint64_t, uint64_t *);
bool ff_vive_lcr_receive_base(uint64_t, uint64_t *);
bool ff_vive_lcr_receive_output(uint64_t);
bool ff_vive_lcr_register_log(uint64_t);
bool ff_vive_lcr_release_units(uint64_t);
bool ff_vive_lcr_remove(uint64_t);
bool ff_vive_lcr_report(uint64_t, uint64_t);
bool ff_vive_lcr_reset(uint64_t);
bool ff_vive_lcr_select_idr(uint64_t);
bool ff_vive_lcr_send_base(uint64_t);
bool ff_vive_lcr_send_output(uint64_t);
bool ff_vive_lcr_side_data(uint64_t, uint64_t *);
bool ff_vive_lcr_source(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_lcr_user_data(uint64_t);
bool vive_lcr_alloc(uint64_t, uint64_t, uint64_t *);
bool vive_lcr_parse(uint64_t, uint64_t *);
bool vive_lcr_picture_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_lcr_process(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcr_release(uint64_t, uint64_t, uint64_t);
bool vive_lcr_unref_frame(uint64_t);
#endif
