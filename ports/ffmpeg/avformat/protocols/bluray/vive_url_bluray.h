/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_BLURAY_H
#define VIVE_URL_BLURAY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_bd_path(const uint8_t *,size_t,uint64_t *);
bool vive_url_bd_open(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_bd_read(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_bd_seek(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_bd_open(uint64_t,uint64_t);
bool ff_vive_bd_info(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_bd_count(uint64_t,uint64_t,uint64_t *);
bool ff_vive_bd_title(uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool ff_vive_bd_select(uint64_t,uint64_t);
bool ff_vive_bd_angle(uint64_t,uint64_t);
bool ff_vive_bd_chapter(uint64_t,uint64_t);
bool ff_vive_bd_close(uint64_t);
bool ff_vive_bd_notice(uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vive_bd_read(uint64_t,uint64_t *);
bool ff_vive_bd_position(uint64_t,uint64_t,uint64_t *);
bool ff_vive_bd_seek(uint64_t,uint64_t,uint64_t *);
#endif
