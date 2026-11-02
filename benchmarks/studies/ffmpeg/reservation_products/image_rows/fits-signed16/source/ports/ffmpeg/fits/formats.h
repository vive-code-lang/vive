/* SPDX-License-Identifier: LGPL-2.1-or-later */
static inline bool fits_planes(enum AVPixelFormat format, unsigned *planes, unsigned *depth)
{
    switch (format) {
    case AV_PIX_FMT_GRAY8:     *planes = 1; *depth = 1; break;
    case AV_PIX_FMT_GRAY16BE:  *planes = 1; *depth = 2; break;
    case AV_PIX_FMT_GBRP:      *planes = 3; *depth = 1; break;
    case AV_PIX_FMT_GBRP16BE:  *planes = 3; *depth = 2; break;
    case AV_PIX_FMT_GBRAP:     *planes = 4; *depth = 1; break;
    case AV_PIX_FMT_GBRAP16BE: *planes = 4; *depth = 2; break;
    default: return false;
    }
    return true;
}
