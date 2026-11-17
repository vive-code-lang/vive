/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/avstring.h"
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "vive_compand.h"

/* FFmpeg accepts the platform scanf syntax, including numeric prefixes.
 * Copying the bounded token also accommodates a final token without a NUL. */
bool vcp_scan_token(const uint8_t *text, size_t size, uint64_t pair,
                    uint64_t *first, uint64_t *second, uint64_t *matched)
{
    char *token = av_strndup((const char *)text, size);
    double a = 0, b = 0;
    if (!token)
        return false;
    int n = pair ? sscanf(token, "%lf/%lf", &a, &b) : sscanf(token, "%lf", &a);
    av_free(token);
    *first = av_double2int(a);
    *second = av_double2int(b);
    *matched = n > 0 ? n : 0;
    return true;
}

bool vcp_curve_point(uint64_t ctx, uint64_t index, uint64_t xb, uint64_t yb)
{
    av_log((void *)(uintptr_t)ctx, AV_LOG_DEBUG, "%d: x=%f y=%f\n", (int)index,
           av_int2double(xb), av_int2double(yb));
    return true;
}

bool vcp_curve_error(uint64_t ctx, uint64_t error)
{
    const char *text = error == 1 ? "Invalid and/or missing input/output value.\n"
                                  : "Transfer function input values must be increasing.\n";
    av_log((void *)(uintptr_t)ctx, AV_LOG_ERROR, "%s", text);
    return true;
}
