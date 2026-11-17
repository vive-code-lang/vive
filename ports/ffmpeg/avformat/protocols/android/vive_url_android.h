/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_URL_ANDROID_H
#define VIVE_URL_ANDROID_H
#include <stdbool.h>
#include <stdint.h>
bool vive_url_android_mode(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_android_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_android_env(uint64_t);
bool ff_vive_android_bindings(uint64_t, uint64_t *);
bool ff_vive_android_application(uint64_t);
bool ff_vive_android_string(uint64_t, uint64_t, uint64_t);
bool ff_vive_android_method(uint64_t, uint64_t, uint64_t *);
bool ff_vive_android_descriptor(uint64_t, uint64_t *);
bool ff_vive_android_detach(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_android_stat(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_android_close(uint64_t);
bool ff_vive_android_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_android_release(uint64_t);
bool ff_vive_android_notice(uint64_t, uint64_t);
#endif
