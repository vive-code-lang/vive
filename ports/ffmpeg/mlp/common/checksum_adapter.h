/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_common.h"

#if CONFIG_LIBVIVE_TRUEHD_CORE
#include <stdatomic.h>

/* The TrueHD filter observes whether this process initialized the demuxer's CRC. */
static atomic_bool mlp_surface_crc_initialized;
bool ff_vive_truehd_crc_ready(void);
bool ff_vive_truehd_crc_ready(void)
{
    return atomic_load_explicit(&mlp_surface_crc_initialized, memory_order_relaxed);
}
#endif

av_cold void ff_mlp_init_crc(void)
{
#if CONFIG_LIBVIVE_TRUEHD_CORE
    atomic_store_explicit(&mlp_surface_crc_initialized, true, memory_order_relaxed);
#endif
    /* The checked polynomial workers use constant tables. */
}

uint16_t ff_mlp_checksum16(const uint8_t *src, unsigned int len)
{
    uint64_t result = 0;
    vive_mlp_checksum16(src, len, &result);
    return result;
}

uint8_t ff_mlp_checksum8(const uint8_t *src, unsigned int len)
{
    uint64_t result = 0;
    vive_mlp_checksum8(src, len, &result);
    return result;
}

uint8_t ff_mlp_restart_checksum(const uint8_t *src, unsigned int bit_size)
{
    uint64_t result = 0;
    vive_mlp_restart_checksum(src, ((size_t)bit_size + 9) / 8, bit_size, &result);
    return result;
}

uint8_t ff_mlp_calculate_parity(const uint8_t *src, unsigned int len)
{
    uint64_t result = 0;
    vive_mlp_parity(src, len, &result);
    return result;
}
