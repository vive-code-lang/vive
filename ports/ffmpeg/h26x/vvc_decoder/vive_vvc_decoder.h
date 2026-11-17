/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DECODER_H
#define VIVE_VVC_DECODER_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_vdrv_open_cbs(uint64_t, uint64_t *);
bool ff_vive_vdrv_read_extra(uint64_t, uint64_t *);
bool ff_vive_vdrv_alloc_contexts(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_open_context(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_open_executor(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_initialized(uint64_t);
bool ff_vive_vdrv_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vdrv_have_contexts(uint64_t, uint64_t *);
bool ff_vive_vdrv_wait(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_finish(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_ready(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_move(uint64_t, uint64_t);
bool ff_vive_vdrv_set_got(uint64_t, uint64_t);
bool ff_vive_vdrv_got(uint64_t, uint64_t *);
bool ff_vive_vdrv_delay(uint64_t, uint64_t);
bool ff_vive_vdrv_drain_dpb(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_prepare(uint64_t, uint64_t, uint64_t);
bool ff_vive_vdrv_decode(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_can_submit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_hardware(uint64_t, uint64_t *);
bool ff_vive_vdrv_failed_hardware(uint64_t, uint64_t);
bool ff_vive_vdrv_submit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vdrv_failed_software(uint64_t, uint64_t);
bool ff_vive_vdrv_advance(uint64_t, uint64_t, uint64_t);
bool ff_vive_vdrv_reset_sei(uint64_t, uint64_t);
bool ff_vive_vdrv_flush_dpb(uint64_t, uint64_t);
bool ff_vive_vdrv_flushed(uint64_t);
bool ff_vive_vdrv_free_fragment(uint64_t);
bool ff_vive_vdrv_close_executor(uint64_t);
bool ff_vive_vdrv_close_context(uint64_t, uint64_t);
bool ff_vive_vdrv_free_contexts(uint64_t);
bool ff_vive_vdrv_close_digest(uint64_t);
bool ff_vive_vdrv_close_parameters(uint64_t);
bool ff_vive_vdrv_close_cbs(uint64_t);
bool vive_vvc_decoder_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_decoder_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vvc_decoder_flush(uint64_t);
bool vive_vvc_decoder_close(uint64_t);
#endif
