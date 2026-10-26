#ifndef VIVE_NETPBM_H
#define VIVE_NETPBM_H

#include "../media.h"

bool vive_pnm_info(const uint8_t *, size_t, uint64_t *kind, uint64_t *width,
                   uint64_t *height, uint64_t *maxval, uint64_t *raster,
                   uint64_t *pixel_bytes);
Transform vive_pnm_decode;
bool vive_pnm_packet(const uint8_t *, size_t, uint64_t eof, uint64_t *status,
                     uint64_t *kind, uint64_t *width, uint64_t *height, uint64_t *maxval,
                     uint64_t *raster, uint64_t *pixel_bytes, uint64_t *consumed);
bool vive_pnm_packet_cadence(uint64_t eof, uint64_t seen, uint64_t missed,
                             uint64_t a, uint64_t b, uint64_t c,
                             uint64_t *previous, uint64_t *current);
bool vive_pnm_packet_recover(const uint8_t *, size_t, uint64_t eof, uint64_t state,
                             uint64_t *next_state, uint64_t *consumed);
bool vive_pnm_packet_tail(const uint8_t *, size_t, uint64_t eof, uint64_t continuing,
                          uint64_t *discarded);
bool vive_pnm_packet_decode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t eof,
                            uint64_t *written, uint64_t *consumed);
bool vive_pnm_encode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t kind,
                     uint64_t width, uint64_t height, uint64_t bits, uint64_t *written);

#endif
