/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_RBSP_H
#define VIVE_HEVC_RBSP_H
#include <stdbool.h>
#include <stdint.h>
bool ff_vive_hrbs_token(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrbs_member(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_hrbs_position(uint64_t, uint64_t *);
bool ff_vive_hrbs_heading(uint64_t, uint64_t);
bool ff_vive_hrbs_messages(uint64_t, uint64_t);
bool ff_vive_hrbs_is_filler(uint64_t, uint64_t *);
bool ff_vive_hrbs_filler_size(uint64_t, uint64_t *);
bool ff_vive_hrbs_set_filler(uint64_t, uint64_t);
bool ff_vive_hrbs_save(uint64_t);
bool ff_vive_hrbs_rewind(uint64_t);
bool ff_vive_hrbs_more(uint64_t, uint64_t *);
bool ff_vive_hrbs_skip(uint64_t);
bool ff_vive_hrbs_ext_size(uint64_t, uint64_t *);
bool ff_vive_hrbs_set_ext(uint64_t, uint64_t);
bool ff_vive_hrbs_ext_alloc(uint64_t, uint64_t);
bool ff_vive_hrbs_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_hrbs_store(uint64_t, uint64_t, uint64_t);
bool vive_hevc_rbsp_padding(uint64_t, uint64_t *);
bool vive_hevc_rbsp_align(uint64_t, uint64_t, uint64_t);
bool vive_hevc_rbsp_header(uint64_t, uint64_t);
bool vive_hevc_rbsp_payload(uint64_t, uint64_t, uint64_t);
bool vive_hevc_rbsp_extension(uint64_t, uint64_t);
#endif
