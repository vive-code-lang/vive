/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_INSTANCE_H
#define VIVE_CBS_INSTANCE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* libavformat embeds its own read-only copy of libavcodec/cbs.c. */
#if defined(AVFORMAT_CBS_H) || defined(VIVE_CBS_FORMAT_INSTANCE)
#define VIVE_CBS_ROOT(name) vive_lavf_cbs_##name
#define VIVE_CBS_HOST(name) ff_lavf_cbs_vive_##name
#else
#define VIVE_CBS_ROOT(name) vive_cbs_##name
#define VIVE_CBS_HOST(name) ff_cbs_vive_##name
#endif
#endif
