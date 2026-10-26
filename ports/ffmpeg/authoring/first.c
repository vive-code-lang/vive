#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_decode_s24be(const uint8_t *src, size_t n, uint8_t *dst,
                       size_t capacity, uint64_t *out)
{
    size_t samples = n / 3;
    if (n % 3 != 0 || samples > capacity / 4)
        return false;

    for (size_t i = 0; i < samples; ++i, src += 3, dst += 4) {
        dst[0] = 0;
        dst[1] = src[2];
        dst[2] = src[1];
        dst[3] = src[0];
    }
    *out = samples * 4;
    return true;
}

bool vive_encode_s24be(const uint8_t *src, size_t n, uint8_t *dst,
                       size_t capacity, uint64_t *out)
{
    size_t samples = n / 4;
    if (n % 4 != 0 || samples > capacity / 3)
        return false;

    for (size_t i = 0; i < samples; ++i, src += 4, dst += 3) {
        dst[0] = src[3];
        dst[1] = src[2];
        dst[2] = src[1];
    }
    *out = samples * 3;
    return true;
}
