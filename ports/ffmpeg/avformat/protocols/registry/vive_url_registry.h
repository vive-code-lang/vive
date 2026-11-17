/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_REGISTRY_H
#define VIVE_URL_REGISTRY_H
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool ff_vive_registry_record(uint64_t,uint64_t *);
bool ff_vive_registry_match(uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_registry_put(uint64_t,uint64_t,uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_url_registry_next(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool vive_url_registry_class(uint64_t,uint64_t,uint64_t *);
bool vive_url_registry_filter(uint64_t,uint64_t,uint64_t,uint64_t);
bool vive_url_registry_equal(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t *);
#endif
#endif
