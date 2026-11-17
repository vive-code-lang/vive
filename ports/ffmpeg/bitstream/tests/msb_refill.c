/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdio.h>
#include <string.h>
#include "state.h"

bool vive_test_take(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_test_peek(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_test_skip(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);

int main(void)
{
    /* The upstream unchecked reader can read arbitrarily far. Give its reference
       adequate zero padding; expose only the requested byte view to Surface. */
    for (int len = 0; len < 17; ++len) {
        uint8_t data[192] = {0}, state[24] = {0};
        for (int i = 0; i < len; ++i) data[i] = 0xb5 + 37 * i;
        for (int first = 0; first < 3; ++first) {
            GetBitContext gb;
            init_get_bits(&gb, data, len * 8);
            vive_ff_load_bits(state, &gb);
            for (int i = first; i < first + 15; ++i) {
                uint64_t actual = 0, expected = 0;
                bool ok;
                switch (i % 4) {
                case 0:
                    expected = get_bits1(&gb);
                    ok = vive_test_take(data, len, state, sizeof(state), 1, &actual);
                    break;
                case 1:
                    expected = show_bits(&gb, 23);
                    ok = vive_test_peek(data, len, state, sizeof(state), 23, &actual);
                    break;
                case 2:
                    expected = get_bits(&gb, 17);
                    ok = vive_test_take(data, len, state, sizeof(state), 17, &actual);
                    break;
                default:
                    skip_bits(&gb, 71);
                    ok = vive_test_skip(data, len, state, sizeof(state), 71);
                }
                uint8_t reference[24] = {0};
                vive_ff_load_bits(reference, &gb);
                if (!ok || actual != expected || memcmp(reference, state, sizeof(state))) {
                    fprintf(stderr, "cached refill mismatch at length %d operation %d\n", len, i);
                    return 1;
                }
            }
        }
    }
    puts("765 cached reads, peeks and skips match FFmpeg through partial and exhausted physical input");
    return 0;
}
