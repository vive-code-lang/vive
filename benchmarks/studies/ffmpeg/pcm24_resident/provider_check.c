/* Grade the public checked span ABI as well as the complete AVCodec corpus. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef bool map_fn(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
extern map_fn vive_decode_s24be;
extern map_fn vive_encode_s24be;

static bool check(map_fn *fn, size_t width, size_t out_width, const uint8_t *src, const uint8_t *expected) {
    uint8_t out[8] = {0};
    uint64_t count = 91;
    if (!fn(src, width, out, sizeof out, &count) || count != out_width || memcmp(out, expected, out_width)) return false;
    memset(out, 0x5c, sizeof out);
    count = 91;
    if (fn(src, width - 1, out, sizeof out, &count) || count != 91 || out[0] != 0x5c) return false;
    if (fn(src, width, out, out_width - 1, &count) || count != 91 || out[0] != 0x5c) return false;
    if (fn(out, width, out, out_width, &count) || count != 91 || out[0] != 0x5c) return false;
    return fn(NULL, 0, NULL, 0, &count) && count == 0;
}

int main(void) {
    const uint8_t packet[] = {0x80,0x12,0xff}, frame[] = {0,0xff,0x12,0x80};
    return !(check(vive_decode_s24be, 3, 4, packet, frame) && check(vive_encode_s24be, 4, 3, frame, packet));
}
