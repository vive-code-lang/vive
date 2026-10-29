#include "views.h"
#include <assert.h>
#include <stdio.h>
/* Intentional provider contract violation, observed while the backing is live. */
static const uint8_t *escaped;
bool ff_read_bytes(const uint8_t *data, size_t len, uint64_t mode, uint64_t *out) {
    (void)len; (void)mode; *out = 77; escaped = data; return false;
}
int main(void) {
    uint8_t packet[34] = {1};
    uint64_t out = 99;
    bool ok = vive_direct(packet, sizeof packet, 1, &out);
    assert(!ok && out == 99 && escaped == packet);
    puts("provider returned false; caller kept output; pointer escaped through the provider");
}
