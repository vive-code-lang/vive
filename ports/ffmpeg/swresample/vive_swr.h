#ifndef VIVE_SWR_FIR_H
#define VIVE_SWR_FIR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_swr_fir_layout(uint64_t, uint64_t, uint64_t *, uint64_t *);

bool vive_swr_fir_s16(const uint8_t *source, size_t source_bytes,
                      const uint8_t *bank, size_t bank_bytes,
                      uint8_t *output, size_t output_bytes,
                      uint64_t count, uint64_t taps, uint64_t stride, uint64_t phases,
                      uint64_t phase, uint64_t fraction, uint64_t denominator,
                      uint64_t advance, uint64_t remainder, uint64_t interpolate, uint64_t big_endian,
                      uint64_t *consumed, uint64_t *next_phase, uint64_t *next_fraction);
bool vive_swr_fir_integer(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_fir_float(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *);
bool vive_swr_point(const uint8_t *, size_t, uint8_t *, size_t,
                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                    uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
