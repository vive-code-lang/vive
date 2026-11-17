/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_timecode.h>

void ff_timecode_set_smpte(unsigned *drop, unsigned *hh, unsigned *mm, unsigned *ss, unsigned *ff,
                           AVRational rate, uint32_t word, int prevent_drop, int skip_field)
{
    uint64_t d, h, m, s, f;
    vive_tc_decode_smpte((int64_t)rate.num, (int64_t)rate.den, word, prevent_drop, skip_field,
                         &d, &h, &m, &s, &f);
    *drop = d;
    *hh = h;
    *mm = m;
    *ss = s;
    *ff = f;
}
