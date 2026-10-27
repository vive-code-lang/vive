#ifndef VIVE_AVUTIL_BACKPTR_H
#define VIVE_AVUTIL_BACKPTR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_av_backptr(uint8_t *history, size_t size, uint64_t back, uint64_t count,
                     uint64_t *written);

#endif
