/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_ICS_H
#define VIVE_AAC_ICS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum ViveAACICSWindow { VIVE_ICS_COMPLETE, VIVE_ICS_RESERVED, VIVE_ICS_LD_WINDOW };
enum ViveAACICSPrediction { VIVE_ICS_NONE, VIVE_ICS_MISSING_TABLE, VIVE_ICS_MAIN,
    VIVE_ICS_LC_PREDICTION, VIVE_ICS_LD_PREDICTION, VIVE_ICS_NO_LTP, VIVE_ICS_LTP };
bool vive_aac_ics_window(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                         uint64_t,uint64_t,uint64_t,uint8_t *,size_t,uint64_t,
                         uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,
                         uint64_t *,uint64_t *,uint64_t *);
bool vive_aac_ics_prediction(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                             uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_aac_ics_limit(uint64_t,uint64_t,uint64_t *);
#endif
