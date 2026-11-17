/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODER_FLUSH_H
#define VIVE_AVC_DECODER_FLUSH_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdcf_drop_refs(uint64_t);
bool vdcf_order(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcf_seek_order(uint64_t, uint64_t, uint64_t);
bool vdcf_previous(uint64_t, uint64_t);
bool vdcf_current(uint64_t, uint64_t *);
bool vdcf_clear_ref(uint64_t);
bool vdcf_delayed(uint64_t, uint64_t, uint64_t *);
bool vdcf_store_delayed(uint64_t, uint64_t, uint64_t);
bool vdcf_release_ec(uint64_t);
bool vdcf_seek_state(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vdcf_forget_sei(uint64_t);
bool vdcf_release_dpb(uint64_t, uint64_t);
bool vdcf_release_current(uint64_t);
bool vdcf_flush_state(uint64_t, uint64_t, uint64_t);
bool vdcf_free_tables(uint64_t);
bool vdcf_initialized(uint64_t, uint64_t);
bool vdcf_hw_flush(uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_decoder_idr(uint64_t, uint8_t *, size_t, uint64_t);
bool vive_avc_decoder_seek(uint64_t, uint8_t *, size_t, uint64_t);
bool vive_avc_decoder_flush(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
#endif
