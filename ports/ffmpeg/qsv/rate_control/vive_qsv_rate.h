/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_QSV_RATE_H
#define VIVE_FFMPEG_QSV_RATE_H
#include <stdbool.h>
#include <stdint.h>

bool vive_qsv_rate_control(uint64_t lookahead, uint64_t qscale, uint64_t vcm,
                           uint64_t have_vcm, uint64_t have_avbr, uint64_t quality,
                           uint64_t bitrate, uint64_t maxrate, uint64_t codec, uint64_t avc, uint64_t hevc,
                           uint64_t av1, uint64_t accuracy, uint64_t convergence, uint64_t lambda,
                           uint64_t *mode, uint64_t *error, uint64_t *default_quality);
#endif
