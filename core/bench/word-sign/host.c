#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern bool vive_word_sign_extend(uint64_t, uint64_t, uint64_t *);
extern bool vive_four_bits(uint64_t, uint64_t *);
extern bool vive_masked_nibble(uint64_t, uint64_t *);
extern bool vive_original_reader(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
extern bool vive_shared_reader(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *);

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "reader") == 0) {
        const uint8_t src[] = {0x91, 0xef, 0x47, 0x80, 0x52, 0xda, 0x19, 0x76, 0x08};
        uint64_t len, pos, width;
        while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &len, &pos, &width) == 3) {
            uint64_t a = 37, b = 41, c = 37, d = 41;
            bool before = vive_original_reader(src, len, pos, width, &a, &b);
            bool after = vive_shared_reader(src, len, pos, width, &c, &d);
            assert(before == after && a == c && b == d);
            printf("%d %" PRIu64 " %" PRIu64 "\n", after, c, d);
        }
        return 0;
    }
    uint64_t raw, width;
    while (scanf("%" SCNu64 " %" SCNu64, &raw, &width) == 2) {
        uint64_t value = 37;
        bool ok = vive_word_sign_extend(raw, width, &value);
        if (width == 4) {
            uint64_t general, masked;
            assert(vive_four_bits(raw, &general) && vive_masked_nibble(raw, &masked));
            assert(general == value && masked == value);
        }
        printf("%d %" PRIu64 "\n", ok, value);
    }
}
