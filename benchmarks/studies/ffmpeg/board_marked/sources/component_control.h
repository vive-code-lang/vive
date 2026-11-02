/* Finite diagnostic for the registered 128-pixel RGB24 and RGBA64LE rows. */
static inline uint64_t lut_control_read(const uint8_t *data, size_t bytes)
{
    uint64_t value = 0;
    memcpy(&value, data, bytes);
    return value;
}

static inline void lut_control_row(const uint8_t *src, uint8_t *dst, size_t pixels,
                                   const uint8_t *tables, unsigned channels, unsigned unit)
{
    const unsigned stride = channels * unit;
    const unsigned bits = 8 * unit;
    const uint64_t mask = unit == 1 ? UINT8_MAX : UINT16_MAX;
    for (size_t x = 0; x < pixels; ++x) {
#if LUT_PACKED_CONTROL
        uint64_t pixel = lut_control_read(src + x * stride, stride);
        uint64_t result = 0;
#endif
        for (unsigned ch = 0; ch < channels; ++ch) {
#if LUT_PACKED_CONTROL
            uint64_t sample = (pixel >> (ch * bits)) & mask;
#else
            uint64_t sample = lut_control_read(src + x * stride + ch * unit, unit);
#endif
            uint64_t output = lut_control_read(tables + 131072 * ch + 2 * sample, 2) & mask;
#if LUT_PACKED_CONTROL
            result |= output << (ch * bits);
#else
            memcpy(dst + x * stride + ch * unit, &output, unit);
#endif
        }
#if LUT_PACKED_CONTROL
        memcpy(dst + x * stride, &result, stride);
#endif
    }
}

#define LUT_CONTROL(NAME, CHANNELS, UNIT) \
static inline bool control_##NAME(const uint8_t *src, size_t ns, uint8_t *dst, size_t nd, \
                                  const uint8_t *tables, size_t nt, uint64_t *written) \
{ \
    if (ns != 128 * CHANNELS * UNIT || nd != ns || nt < CHANNELS * 131072) \
        return vive_lut_##NAME(src, ns, dst, nd, tables, nt, written); \
    lut_control_row(src, dst, 128, tables, CHANNELS, UNIT); \
    *written = 128; \
    return true; \
} \
static inline bool control_##NAME##_inplace(uint8_t *dst, size_t nd, const uint8_t *tables, \
                                            size_t nt, uint64_t *written) \
{ \
    if (nd != 128 * CHANNELS * UNIT || nt < CHANNELS * 131072) \
        return vive_lut_##NAME##_inplace(dst, nd, tables, nt, written); \
    lut_control_row(dst, dst, 128, tables, CHANNELS, UNIT); \
    *written = 128; \
    return true; \
}
LUT_CONTROL(rgb8, 3, 1)
LUT_CONTROL(rgba16, 4, 2)
#undef LUT_CONTROL
#define vive_lut_rgb8 control_rgb8
#define vive_lut_rgb8_inplace control_rgb8_inplace
#define vive_lut_rgba16 control_rgba16
#define vive_lut_rgba16_inplace control_rgba16_inplace
