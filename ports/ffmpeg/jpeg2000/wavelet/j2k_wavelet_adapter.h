/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_J2K_WAVELET_LOCAL
#include VIVE_J2K_WAVELET_LOCAL
#else
#include "j2k_wavelet.h"
#endif

static int j2k_transform(DWTContext *s, void *data, int inverse)
{
    int last = s->ndeclevels - 1;
    int w, h;
    size_t line_count;
    void *line;
    if (last < 0)
        return 0;
    if (s->type >= FF_DWT_NB)
        return -1;

    w = s->linelen[last][0];
    h = s->linelen[last][1];
    line = s->type == FF_DWT97 ? (void *)s->f_linebuf : (void *)s->i_linebuf;
    line_count = FFMAX(w, h) + (s->type == FF_DWT53 ? 6 : 12);
    return vive_j2k_wavelet(data, 4 * (size_t)w * h, line, 4 * line_count,
                            (const uint8_t *)s->linelen, sizeof(s->linelen),
                            (const uint8_t *)s->mod, sizeof(s->mod),
                            s->ndeclevels, s->type, inverse, HAVE_BIGENDIAN) ? 0 : -1;
}

int ff_dwt_encode(DWTContext *s, void *data)
{
    return j2k_transform(s, data, 0);
}

int ff_dwt_decode(DWTContext *s, void *data)
{
    return j2k_transform(s, data, 1);
}
