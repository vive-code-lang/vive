/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PS_TABLES_FLOAT_H
#define VIVE_AAC_PS_TABLES_FLOAT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VIVE_PSR_TABLE_OUT uint8_t *, size_t
#define VIVE_PSR_TABLE_IN const uint8_t *, size_t
bool vive_aac_ps_tables_float(VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT,
                             VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT,
                             VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_OUT, VIVE_PSR_TABLE_IN, VIVE_PSR_TABLE_IN,
                             VIVE_PSR_TABLE_IN, VIVE_PSR_TABLE_IN, uint64_t);
#undef VIVE_PSR_TABLE_OUT
#undef VIVE_PSR_TABLE_IN
#endif
