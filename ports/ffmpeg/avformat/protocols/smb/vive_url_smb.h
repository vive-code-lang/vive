/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_SMB_H
#define VIVE_URL_SMB_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool vive_url_smb_close(uint64_t);
bool vive_url_smb_open(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_smb_seek(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_smb_io(uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_smb_entry(const uint8_t *,size_t,uint64_t,uint64_t *,uint64_t *);
bool vive_url_smb_attributes(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_url_smb_next(uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_options(uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_smb_context(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_file(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_dir_open(uint64_t,uint64_t *);
bool ff_vive_smb_update_stat(uint64_t);
bool ff_vive_smb_target(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_smb_change(uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_release(uint64_t,uint64_t);
bool ff_vive_smb_notice(uint64_t,uint64_t,uint64_t);
bool ff_vive_smb_io(uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_sizes(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_smb_grow(uint64_t,uint64_t);
bool ff_vive_smb_seek(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_smb_next(uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_smb_entry(uint64_t,uint64_t,uint64_t *);
#endif
