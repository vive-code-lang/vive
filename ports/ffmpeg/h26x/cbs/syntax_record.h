/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H26X_CBS_SYNTAX_RECORD_H
#define VIVE_H26X_CBS_SYNTAX_RECORD_H
#include "syntax_field.h"
#include "syntax_member.h"

/* FFV_CBS_INFER names a syntax event. GET and SET only access native fields
 * already decoded or derived by the checked grammar. */
enum { FFV_CBS_GET = FFV_CBS_INFER + 1, FFV_CBS_SET };

static inline bool ffv_cbs_record_field(FFViveCBSSyntax *io, const FFViveCBSMember *member,
                                       void *ptr, const int *subscripts, int encoding, int width,
                                       uint64_t low, uint64_t high, uint64_t *out)
{
    if (encoding == FFV_CBS_GET) {
        *out = ffv_cbs_member_load(ptr, member);
        return true;
    }
    if (encoding == FFV_CBS_SET) {
        ffv_cbs_member_store(ptr, member, low);
        *out = low;
        return true;
    }
    int64_t value = io->gb ? 0 : ffv_cbs_member_load(ptr, member);
    if (!ffv_cbs_syntax_field(io, encoding, width, member->label, subscripts, low, high, &value))
        return false;
    if (io->gb)
        ffv_cbs_member_store(ptr, member, value);
    *out = value;
    return true;
}
#define FFV_CBS_SYNTAX_ENTRY(ctx, rw, checked, ...) do { \
    FFViveCBSSyntax j = FFV_CBS_CURSOR(ctx, rw); \
    return checked((uintptr_t)&j, __VA_ARGS__) ? 0 : (j.error < 0 ? j.error : AVERROR_BUG); \
} while (0)
#endif
