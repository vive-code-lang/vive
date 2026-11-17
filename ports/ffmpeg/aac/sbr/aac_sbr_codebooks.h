/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AAC_SBR_BOOKS_H
#define FF_VIVE_AAC_SBR_BOOKS_H
#include <vive_aac_sbr.h>
#include "libavcodec/vlc.h"

typedef struct FFViveAACBooks {
    VLCInitState *workspace;
    const VLCElem **dest;
    const uint8_t (*codes)[2];
    const int8_t *bias;
} FFViveAACBooks;

static inline void ff_vive_aac_books(VLCInitState *state, const VLCElem **dest,
                                     const uint8_t codes[][2], const int8_t *bias,
                                     const uint8_t *sizes, size_t n,
                                     unsigned ps)
{
    FFViveAACBooks books = { state, dest, codes, bias };
    vive_aac_sbr_install_books((uintptr_t)&books, sizes, n, ps);
}
#endif
