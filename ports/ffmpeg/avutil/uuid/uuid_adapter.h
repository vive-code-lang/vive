/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_uuid.h"
#include "vive_ff_overlap_view.h"
#include "libavutil/avassert.h"

static int uuid_decode(const char *text, size_t length, AVUUID output, bool urn)
{
    FFViveOverlapView v = ff_vive_overlap_view((const uint8_t *)text, length, output, AV_UUID_LEN);
    return vive_ff_uuid_decode(v.prefix, v.before, v.suffix, v.after, output, AV_UUID_LEN,
                               v.middle, v.shared, urn) ? 0 : AVERROR(EINVAL);
}
int av_uuid_parse(const char *text, AVUUID output)
{
    return uuid_decode(text, strlen(text), output, false);
}
int av_uuid_parse_range(const char *first, const char *end, AVUUID output)
{
    ptrdiff_t length = end - first;
    return uuid_decode(first, length < 0 ? 0 : (size_t)length, output, false);
}
int av_uuid_urn_parse(const char *text, AVUUID output)
{
    return uuid_decode(text, strlen(text), output, true);
}
void av_uuid_unparse(const AVUUID uuid, char *text)
{
    FFViveOverlapView v = ff_vive_overlap_view(uuid, AV_UUID_LEN, (uint8_t *)text, 37);
    av_assert0(vive_ff_uuid_encode(v.prefix, v.before, v.suffix, v.after, (uint8_t *)text, 37,
                                   v.middle, v.shared));
}
