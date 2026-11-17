/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <stdio.h>
#include "libavformat/rtmpcrypt.h"

int main(void)
{
    for (int type = 8; type <= 9; type++) {
        for (int n = 0; n < 1024; n++) {
            uint8_t signature[32], digest[32];
            for (int i = 0; i < 32; i++) {
                signature[i] = n + 131 * i;
                digest[i] = n * 17 + i * 139;
            }
            ff_rtmpe_encrypt_sig(NULL, signature, digest, type);
            if (fwrite(signature, 1, sizeof(signature), stdout) != sizeof(signature))
                return 1;
        }
    }
    return 0;
}
