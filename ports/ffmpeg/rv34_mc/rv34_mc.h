/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RV34_MC_H
#define VIVE_RV34_MC_H
#include <stdbool.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_rv34_mc_predict(uint64_t ctx, uint64_t mode, uint64_t kind,
                          uint64_t mbx, uint64_t mby, uint64_t width, uint64_t height,
                          uint64_t stride, uint64_t third, uint64_t weight, uint64_t x,
                          uint64_t y, uint64_t offset, uint64_t w, uint64_t h, uint64_t dir);
#endif
bool ff_vive_rv34_vector(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rv34_await(uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_extend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_luma(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_chroma(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_rv34_blend(uint64_t, uint64_t);
#endif
