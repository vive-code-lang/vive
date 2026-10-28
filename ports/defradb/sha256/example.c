#include "sha256.h"
#include <stdio.h>

int main(void) {
    uint8_t context[VIVE_SHA256_CONTEXT_BYTES], digest[VIVE_SHA256_DIGEST_BYTES];
    uint8_t chunk[4096];
    if (!vive_sha256_start(context, sizeof context)) return 1;

    size_t size;
    while ((size = fread(chunk, 1, sizeof chunk, stdin)) > 0) {
        if (!vive_sha256_update(context, sizeof context, chunk, size)) return 1;
    }
    if (ferror(stdin) || !vive_sha256_final(context, sizeof context, digest, sizeof digest)) return 1;
    for (size_t i = 0; i < sizeof digest; ++i) printf("%02x", (unsigned)digest[i]);
    return puts("") == EOF;
}
