#ifndef VIVE_MJPEG_H
#define VIVE_MJPEG_H

#include "../media.h"

bool vive_mjpeg_info(const uint8_t *, size_t, uint64_t *width, uint64_t *height,
                     uint64_t *layout, uint64_t *pixel_bytes);
bool vive_mjpeg_decode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *written,
                       uint64_t *consumed);

#endif
