/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VSS_SOURCE
int VSS_ENTRY(VVCContext *, AVCodecContext *, const H266RawSPS *, int);
int VSS_ENTRY(VVCContext *d, AVCodecContext *c, const H266RawSPS *r, int clvss)
{
    return decode_sps(&d->ps, c, r, clvss);
}
