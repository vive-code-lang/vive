/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <flac_encode_vive.h>

/* Linked before the provider archive to make selection observable at the
 * public AVCodec entry, including calls with explicit compression options. */
bool vive_flac_enc_unpack(const uint8_t *input, size_t size, uint8_t *plane, size_t plane_size,
                          uint64_t channels, uint64_t channel, uint64_t bits, uint64_t big)
{
    fprintf(stderr, "refused Vive FLAC unpack ch=%" PRIu64 " plane=%" PRIu64
                    " samples=%zu bits=%" PRIu64 "\n", channels, channel, plane_size / 4, bits);
    return false;
}
