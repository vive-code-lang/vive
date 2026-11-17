/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool ff_vive_rkd_make_packet(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rkd_packet_eos(uint64_t);
bool ff_vive_rkd_submit(uint64_t, uint64_t *);
bool ff_vive_rkd_finish_packet(uint64_t);
bool ff_vive_rkd_first(uint64_t, uint64_t);
bool ff_vive_rkd_eos(uint64_t, uint64_t *);
bool ff_vive_rkd_mark_eos(uint64_t);
bool ff_vive_rkd_used(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rkd_packet_size(uint64_t, uint64_t *);
bool ff_vive_rkd_next(uint64_t, uint64_t *);
bool ff_vive_rkd_send(uint64_t, uint64_t *);
bool ff_vive_rkd_unref_packet(uint64_t);
bool ff_vive_rkd_retrieve(uint64_t, uint64_t *);
bool vive_rkd_send(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rkd_receive(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_pull(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rkd_events(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rkd_drop(uint64_t);
bool ff_vive_rkd_changed(uint64_t);
bool ff_vive_rkd_pool(uint64_t, uint64_t *);
bool ff_vive_rkd_init_pool(uint64_t, uint64_t *);
bool ff_vive_rkd_properties(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rkd_fields(uint64_t, uint64_t, uint64_t);
bool ff_vive_rkd_publish(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rkd_drm_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rkd_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_alloc(uint64_t, uint64_t *);
bool ff_vive_rkd_support(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_create(uint64_t, uint64_t *);
bool ff_vive_rkd_init(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_block(uint64_t, uint64_t *);
bool ff_vive_rkd_timeout(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_group(uint64_t, uint64_t *);
bool ff_vive_rkd_attach(uint64_t, uint64_t *);
bool ff_vive_rkd_limit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rkd_device(uint64_t, uint64_t *);
bool ff_vive_rkd_init_device(uint64_t, uint64_t *);
bool ff_vive_rkd_reset(uint64_t, uint64_t *);
bool ff_vive_rkd_destroy(uint64_t);
bool ff_vive_rkd_put_group(uint64_t);
bool ff_vive_rkd_unref_buffers(uint64_t);
bool vive_rkd_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_rkd_close(uint64_t, uint64_t, uint64_t);
bool vive_rkd_flush(uint64_t);
