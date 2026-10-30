#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

bool vive_map_u24be_u24le(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

bool vive_exercise(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_partial_table(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_lookup_output(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_lookup_inplace(uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_lookup_words(uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_exercise_inplace(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_captured_output(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_inplace_unary(uint8_t *, size_t, uint64_t *);
bool vive_toggle32(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_cancel32(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);

struct map_case {
    uint64_t mode;
    size_t n, cap;
    uint8_t src[32], expected[32];
    uint64_t result;
};
static const struct map_case cases[] = {
#include "cases.inc"
};

static const struct {
    uint64_t mode;
    size_t len;
    uint64_t context;
    uint8_t src[32], expected[32];
    bool ok;
    uint64_t result;
} inplace[] = {
#include "inplace.inc"
};

int main(void) {
    /* Exact-size objects put an ASan redzone immediately after each three-byte cell. */
    const uint8_t packed[3] = {1, 2, 3};
    uint8_t little[3] = {0};
    uint64_t length;
    assert(vive_map_u24be_u24le(packed, sizeof packed, little, sizeof little, &length));
    assert(length == 3 && little[0] == 4 && little[1] == 2 && little[2] == 1);

    const uint8_t one[] = {1,0,0,0};
    uint8_t word[] = {9,8,7,6};
    const uint64_t high = UINT64_C(1) << 32;
    assert(vive_toggle32(one, 0, word, 0, high, &length) && length == 0);
    assert(!vive_toggle32(one, 4, word, 4, high, &length) && length == 0);
    assert(memcmp(word, (const uint8_t[]){9,8,7,6}, 4) == 0);
    assert(vive_toggle32(one, 4, word, 4, UINT32_C(0x80000000), &length));
    assert(length == 4 && memcmp(word, (const uint8_t[]){128,0,0,1}, 4) == 0);
    assert(vive_cancel32(one, 4, word, 4, high, &length));
    assert(length == 4 && memcmp(word, (const uint8_t[]){0,0,0,1}, 4) == 0);

    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        const struct map_case *c = &cases[i];
        _Alignas(uint64_t) uint8_t input[34], output[34];
        memset(input, 231, sizeof input);
        memcpy(input + 1, c->src, c->n);
        memset(output, 231, sizeof output);
        uint64_t result = UINT64_MAX;
        bool ok = vive_exercise(c->n ? input + 1 : NULL, c->n,
                                c->cap ? output + 1 : NULL, c->cap, c->mode, &result);
        assert(ok == (c->result != UINT64_MAX) && result == c->result);
        assert(memcmp(input + 1, c->src, c->n) == 0);
        assert(memcmp(output + 1, c->expected, c->cap) == 0);
        assert(output[0] == 231 && output[c->cap + 1] == 231);
    }

    /* The annotation's u8 result width applies only within its four table entries. */
    const uint8_t source[] = {3, 0, 4, 0};
    uint8_t destination[] = {231, 231, 231};
    uint64_t result = 17;
    assert(!vive_partial_table(source, sizeof source, destination, sizeof destination, &result));
    assert(result == 17 && destination[0] == 3 && destination[1] == 231 && destination[2] == 231);
    for (size_t i = 0; i < sizeof inplace / sizeof inplace[0]; ++i) {
        _Alignas(uint64_t) uint8_t buf[34];
        memset(buf, 231, sizeof buf);
        memcpy(buf + 1, inplace[i].src, inplace[i].len);
        result = UINT64_MAX;
        bool ok = vive_exercise_inplace(inplace[i].len ? buf + 1 : NULL, inplace[i].len,
                                        inplace[i].mode, inplace[i].context, &result);
        assert(ok == inplace[i].ok && result == inplace[i].result);
        assert(!memcmp(buf + 1, inplace[i].expected, inplace[i].len));
        assert(buf[0] == 231 && buf[inplace[i].len + 1] == 231);
    }
    uint8_t data[] = {1, 2}, wide[4], expected[] = {0, 6, 0, 7};
    assert(vive_captured_output(data, 2, wide, sizeof wide, 5, &result));
    assert(result == 4 && !memcmp(wide, expected, 4));
    assert(vive_inplace_unary(wide, sizeof wide, &result));
    assert(result == 4 && wide[1] == 7 && wide[3] == 8);
    uint64_t shared = 1;
    assert(!vive_inplace_unary((uint8_t *)&shared, sizeof shared, &shared) && shared == 1);
    uint8_t table[] = {10,12,14}, indexed[] = {2,0}, applied[2];
    assert(vive_lookup_output(indexed, 2, applied, 2, table, 3, &result));
    assert(result == 2 && applied[0] == 14 && applied[1] == 10);
    indexed[0] = 1;
    indexed[1] = 3;
    result = 17;
    assert(!vive_lookup_inplace(indexed, 2, table, 3, &result));
    assert(result == 17 && indexed[0] == 12 && indexed[1] == 3);
    assert(!vive_lookup_inplace(table, 2, table, 3, &result));
    assert(result == 17 && table[0] == 10 && table[1] == 12 && table[2] == 14);
    uint8_t words[] = {0, 1, 0, 3};
    assert(!vive_lookup_words(words, 3, table, 3, &result));
    assert(result == 17 && words[1] == 1);
    assert(!vive_lookup_words(words, 4, table, 3, &result));
    assert(result == 17 && words[1] == 12 && words[3] == 3);
}
