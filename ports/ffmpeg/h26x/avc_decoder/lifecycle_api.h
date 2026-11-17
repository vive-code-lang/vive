/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODER_LIFECYCLE_API_H
#define VIVE_AVC_DECODER_LIFECYCLE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vdcl_alloc(uint64_t, uint64_t, uint64_t);
bool vdcl_attach_decoder(uint64_t, uint64_t);
bool vdcl_attach_er(uint64_t, uint64_t);
bool vdcl_attach_tables(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_dc(uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_detach_table(uint64_t);
bool vdcl_er(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_er_maps(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_er_mode(uint64_t, uint64_t);
bool vdcl_er_policy(uint64_t, uint64_t *);
bool vdcl_error_pool(uint64_t);
bool vdcl_extra(uint64_t, uint64_t, uint64_t *);
bool vdcl_extra_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdcl_flush(uint64_t);
bool vdcl_free(uint64_t, uint64_t);
bool vdcl_free_frame(uint64_t, uint64_t);
bool vdcl_free_scratch(uint64_t, uint64_t);
bool vdcl_free_slices(uint64_t);
bool vdcl_init_er(uint64_t, uint64_t *);
bool vdcl_log(uint64_t, uint64_t);
bool vdcl_maps(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_new_frame(uint64_t, uint64_t);
bool vdcl_packet(uint64_t);
bool vdcl_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdcl_pool_drop(uint64_t, uint64_t);
bool vdcl_ps(uint64_t);
bool vdcl_queue(uint64_t);
bool vdcl_refs(uint64_t);
bool vdcl_reorder(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vdcl_reset_scratch(uint64_t);
bool vdcl_seed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcl_sei(uint64_t);
bool vdcl_set_reorder(uint64_t, uint64_t);
bool vdcl_slice(uint64_t, uint64_t, uint64_t *);
bool vdcl_slice_count(uint64_t, uint64_t);
bool vdcl_slices(uint64_t, uint64_t);
bool vdcl_unref(uint64_t);
bool vdcl_vlc_once(uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_decoder_alloc_tables(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_decoder_end(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_decoder_er_maps(uint8_t *p0, size_t, uint8_t *p1, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_decoder_free_tables(uint64_t, uint64_t, uint64_t);
bool vive_avc_decoder_init(uint64_t, uint64_t, uint8_t *p2, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avc_decoder_mb_maps(uint8_t *p0, size_t, uint8_t *p1, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_avc_decoder_slice_context(uint64_t, uint64_t, uint8_t *p2, size_t);
#endif
#endif
