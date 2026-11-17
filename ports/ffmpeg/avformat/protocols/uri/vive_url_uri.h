/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_URI_H
#define VIVE_URL_URI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_url_uri_components(const uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_url_uri_join(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_url_uri_resolve(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#endif
