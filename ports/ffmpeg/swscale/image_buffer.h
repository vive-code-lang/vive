#ifndef VIVE_SWS_IMAGE_BUFFER_H
#define VIVE_SWS_IMAGE_BUFFER_H

#include <stdbool.h>
#include <stdint.h>

/* Convert an owned, tightly packed image, replacing it only on success. */
bool vive_reformat_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                         const char *source_format, const char *requested_format);

#endif
