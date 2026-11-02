/* Numeric row control. The checked caller has opened the complete byte spans. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(RGB10_NATIVE_WORDS)
#define RGB10_NATIVE_BIG (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
#endif

static inline uint16_t rgb10_load16(const uint8_t *p, bool big)
{
#ifdef RGB10_NATIVE_WORDS
    uint16_t value;
    memcpy(&value, p, sizeof(value));
    return big == RGB10_NATIVE_BIG ? value : __builtin_bswap16(value);
#else
    return big ? (uint16_t)p[0] << 8 | p[1] : (uint16_t)p[1] << 8 | p[0];
#endif
}

static inline void rgb10_store16(uint8_t *p, uint16_t value, bool big)
{
#ifdef RGB10_NATIVE_WORDS
    if (big != RGB10_NATIVE_BIG) value = __builtin_bswap16(value);
    memcpy(p, &value, sizeof(value));
#else
    p[0] = big ? value >> 8 : value;
    p[1] = big ? value : value >> 8;
#endif
}

static inline uint32_t rgb10_load32(const uint8_t *p, bool big)
{
#ifdef RGB10_NATIVE_WORDS
    uint32_t value;
    memcpy(&value, p, sizeof(value));
    return big == RGB10_NATIVE_BIG ? value : __builtin_bswap32(value);
#else
    uint32_t low = rgb10_load16(p, big), high = rgb10_load16(p + 2, big);
    return big ? low << 16 | high : high << 16 | low;
#endif
}

static inline void rgb10_store32(uint8_t *p, uint32_t value, bool big)
{
#ifdef RGB10_NATIVE_WORDS
    if (big != RGB10_NATIVE_BIG) value = __builtin_bswap32(value);
    memcpy(p, &value, sizeof(value));
#else
    rgb10_store16(p, big ? value >> 16 : value, big);
    rgb10_store16(p + 2, big ? value : value >> 16, big);
#endif
}

static inline __attribute__((always_inline)) void rgb10_unpack(const uint8_t *restrict src, uint8_t *restrict red,
                                  uint8_t *restrict green, uint8_t *restrict blue, size_t width,
                                  bool big, bool host, uint64_t rs, uint64_t gs, uint64_t bs)
{
    for (size_t x = 0; x < width; ++x) {
        uint64_t pixel = rgb10_load32(src + 4*x, big);
        rgb10_store16(red + 2*x, (pixel >> (rs & 63)) & 1023, host);
        rgb10_store16(green + 2*x, (pixel >> (gs & 63)) & 1023, host);
        rgb10_store16(blue + 2*x, (pixel >> (bs & 63)) & 1023, host);
    }
}

static inline void rgb10_c_decode(const uint8_t *restrict src, uint8_t *restrict red,
                                  uint8_t *restrict green, uint8_t *restrict blue, size_t width,
                                  bool big, bool host, uint64_t rs, uint64_t gs, uint64_t bs)
{
#ifdef RGB10_FIXED_SHIFTS
    if (rs == 20 && gs == 10 && bs == 0) {
        rgb10_unpack(src, red, green, blue, width, big, host, 20, 10, 0);
        return;
    }
    if (rs == 22 && gs == 12 && bs == 2) {
        rgb10_unpack(src, red, green, blue, width, big, host, 22, 12, 2);
        return;
    }
    if (rs == 0 && gs == 10 && bs == 20) {
        rgb10_unpack(src, red, green, blue, width, big, host, 0, 10, 20);
        return;
    }
#endif
    rgb10_unpack(src, red, green, blue, width, big, host, rs, gs, bs);
}

static inline void rgb10_c_encode(const uint8_t *red, const uint8_t *green, const uint8_t *blue,
                                  uint8_t *restrict dst, size_t width, uint64_t kind, bool host)
{
    unsigned shift = kind == 0 ? 0 : 2;
    for (size_t x = 0; x < width; ++x) {
        uint32_t r = rgb10_load16(red + 2*x, host);
        uint32_t g = rgb10_load16(green + 2*x, host);
        uint32_t b = rgb10_load16(blue + 2*x, host);
        uint32_t pixel = (r << 20 | g << 10 | b) << shift;
        rgb10_store32(dst + 4*x, pixel, kind != 2);
    }
}
