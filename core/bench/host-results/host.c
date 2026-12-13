#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_frame_value.h"
#include "vive_three_value.h"
#include "vive_named_value.h"

bool vive_frame_shape(const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_three(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_one(uint64_t, uint64_t *);
bool vive_copy_pair(const uint8_t *, size_t, uint8_t *, size_t);

int main(void) {
    uint8_t pair[] = {3,4}, saved[] = {7,8};
    assert(!vive_copy_pair(pair, 1, saved, 2));
    assert(saved[0] == 3 && saved[1] == 8);
    assert(vive_copy_pair(pair, 2, saved, 2) && saved[1] == 4);
    assert(!vive_copy_pair(pair, 2, pair + 1, 1) && pair[1] == 4);

    uint8_t src[] = {7}, dst[] = {9};
    uint64_t pcm = 77, consumed = 99;
    assert(vive_frame_shape(src, 1, dst, 1, 2, 48000, 16, 512, &pcm, &consumed));
    assert(pcm == UINT64_C(0x100000001) && consumed == UINT64_C(0x200000202) && dst[0] == 2);

    for (uint64_t rate = 0; rate < 2; ++rate) {
        pcm = 77; consumed = 99; dst[0] = 9;
        assert(!vive_frame_shape(src, 1, dst, 1, 2, rate, 16, 512, &pcm, &consumed));
        assert(pcm == 77 && consumed == 99 && dst[0] == 2);
    }

    dst[0] = 9;
    assert(!vive_frame_shape(src, 1, dst, 1, 2, 48000, 16, 512, &pcm, &pcm));
    assert(!vive_frame_shape(src, 1, dst, 1, 2, 48000, 16, 512, &pcm, NULL));
    assert(!vive_frame_shape((uint8_t *)&consumed + 7, 1, dst, 1, 2, 48000, 16, 512, &pcm, &consumed));
    assert(!vive_frame_shape(src, 1, (uint8_t *)&pcm, 1, 2, 48000, 16, 512, &pcm, &consumed));
    assert(pcm == 77 && consumed == 99 && dst[0] == 9);

    /* Empty ranges own no bytes, even at an output address. */
    assert(vive_frame_shape((uint8_t *)&pcm, 0, (uint8_t *)&consumed, 0, 2, 48000, 16, 512, &pcm, &consumed));
    assert(pcm == UINT64_C(0x100000001) && consumed == UINT64_C(0x200000202));
    assert(vive_frame_shape(NULL, 0, NULL, 0, 2, 48000, 16, 512, &pcm, &consumed));

    uint64_t words[3] = {0,0,0};
    assert(vive_three(7, words, words + 1, words + 2));
    assert(words[0] == 7 && words[1] == 8 && words[2] == 9);
    assert(!vive_three(17, words, words + 1, words));
    assert(!vive_three(17, words, words + 1, words + 1));
    assert(!vive_three(17, NULL, words + 1, words + 2));
    assert(words[0] == 7 && words[1] == 8 && words[2] == 9);
    assert(vive_one(41, &pcm) && pcm == 42);

    struct vive_three_value_result triple = vive_three_value(7);
    assert(triple.ok && triple.out_a == 7 && triple.out_b == 8 && triple.out_c == 9);
    struct vive_named_value_result named = vive_named_value();
    assert(named.ok && named.out_switch == 3 && named.out1 == 5 && named.out_field_name == 7);
    struct vive_frame_value_result frame = vive_frame_value(src, 1, dst, 1, 2, 48000, 16, 512);
    assert(frame.ok && !frame.refused && frame.out_pcm == UINT64_C(0x100000001) && frame.out_consumed == UINT64_C(0x200000202));
    for (uint64_t rate = 0; rate < 2; ++rate) {
        dst[0] = 9;
        frame = vive_frame_value(src, 1, dst, 1, 2, rate, 16, 512);
        assert(!frame.ok && frame.refused == (rate == 0) && !frame.out_consumed && dst[0] == 2);
        assert(frame.out_pcm == (rate == 0 ? UINT64_C(0x100000001) : 0));
    }
    src[0] = 7;
    frame = vive_frame_value(src, 1, src, 1, 2, 48000, 16, 512);
    assert(!frame.ok && !frame.refused && !frame.out_pcm && !frame.out_consumed && src[0] == 7);
    frame = vive_frame_value(NULL, 0, NULL, 0, 2, 48000, 16, 512);
    assert(frame.ok && frame.out_pcm == UINT64_C(0x100000001));
}
