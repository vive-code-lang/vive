#ifndef VIVE_PAM_H
#define VIVE_PAM_H

#include "../media.h"

bool vive_pam_info(const uint8_t *, size_t, uint64_t *width, uint64_t *height,
                   uint64_t *depth, uint64_t *maxval, uint64_t *raster,
                   uint64_t *pixel_bytes, uint64_t *consumed);
Transform vive_pam_decode;
bool vive_pam_encode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t width,
                     uint64_t height, uint64_t depth, uint64_t maxval, uint64_t *written);

#endif
