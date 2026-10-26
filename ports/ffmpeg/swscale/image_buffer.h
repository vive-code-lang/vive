#ifndef VIVE_SWS_IMAGE_BUFFER_H
#define VIVE_SWS_IMAGE_BUFFER_H

#include "resize.h"

/* A zero width and height select the stream's first frame geometry. */
struct ViveImageTarget {
    uint64_t width, height;
    enum ViveSwsFilter filter;
};

/* Transform an owned, tightly packed image, replacing it only on success. */
bool vive_render_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                       const char *source_format, const char *requested_format,
                       struct ViveImageTarget target);

bool vive_reformat_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                         const char *source_format, const char *requested_format);

#endif
