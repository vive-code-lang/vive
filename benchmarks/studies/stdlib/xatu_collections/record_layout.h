#ifndef XATU_RECORD_LAYOUT_H
#define XATU_RECORD_LAYOUT_H
#include <stdint.h>
typedef struct xatu_coefficient {
    uint8_t channel, padding[3];
    uint32_t offset;
} xatu_coefficient;
#endif
