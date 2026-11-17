/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_SFTP_H
#define VIVE_URL_SFTP_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
bool vive_url_sftp_credentials(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_url_sftp_open(uint64_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_sftp_close(uint64_t);
bool vive_url_sftp_same(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                        uint64_t,uint64_t,uint64_t *);
bool vive_url_sftp_seek(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_sftp_io(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_sftp_attr(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_url_sftp_next(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_policy(uint64_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_sftp_credentials(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vive_sftp_setup(uint64_t,uint64_t,uint64_t);
bool ff_vive_sftp_auth(uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_methods(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_sftp_release(uint64_t,uint64_t);
bool ff_vive_sftp_note(uint64_t,uint64_t);
bool ff_vive_sftp_error(uint64_t,uint64_t *);
bool ff_vive_sftp_file_open(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_stat_size(uint64_t);
bool ff_vive_sftp_opendir(uint64_t,uint64_t *);
bool ff_vive_sftp_target_type(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_sftp_modify(uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_sizes(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_sftp_resize(uint64_t,uint64_t);
bool ff_vive_sftp_seek(uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_io(uint64_t,uint64_t,uint64_t *);
bool ff_vive_sftp_inspect(uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_sftp_publish(uint64_t,uint64_t *);
#endif
