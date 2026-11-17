/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vvc_sao_control.h"

static int get_virtual_boundary(const VVCFrameContext *fc, int pos, int vertical)
{
    const VVCSPS *s = fc->ps.sps;
    const VVCPH *p = &fc->ps.ph;
    const uint16_t *coords = vertical ? p->vb_pos_x : p->vb_pos_y;
    size_t count = vertical ? p->num_ver_vbs : p->num_hor_vbs;
    uint64_t value;
    av_assert0(vive_vvc_sao_virtual_boundary((const uint8_t *)coords, count * sizeof(*coords),
        s->r->sps_virtual_boundaries_enabled_flag, (uint64_t)pos << s->ctb_log2_size_y,
        s->ctb_size_y, HAVE_BIGENDIAN, &value));
    return value;
}
