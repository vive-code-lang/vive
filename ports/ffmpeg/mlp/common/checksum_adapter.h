/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mlp_common.h"

av_cold void ff_mlp_init_crc(void)
{
    /* Surface materializes each polynomial's constant table in the worker. */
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
