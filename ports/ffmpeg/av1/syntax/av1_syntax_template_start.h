/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_syntax_host.h"
#ifdef READ
#define AV1_SYNTAX_JOB(cursor,raw) { .ctx = ctx, .gb = cursor, .record = raw, .error = AVERROR_INVALIDDATA }
#else
#define AV1_SYNTAX_JOB(cursor,raw) { .ctx = ctx, .pb = cursor, .record = raw, .error = AVERROR_INVALIDDATA }
#endif
