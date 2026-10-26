#ifndef VIVE_NETPBM_H
#define VIVE_NETPBM_H

#include "../media.h"

bool vive_pnm_info(const uint8_t *, size_t, uint64_t *kind, uint64_t *width,
                   uint64_t *height, uint64_t *maxval, uint64_t *raster,
                   uint64_t *pixel_bytes);
Transform vive_pnm_decode;
bool vive_pnm_encode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t kind,
                     uint64_t width, uint64_t height, uint64_t bits, uint64_t *written);

#endif
