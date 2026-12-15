#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool vive_mixed_divisor(uint64_t value, uint64_t *out);
bool vive_dynamic_state(uint64_t value, uint64_t *out);
bool vive_repeated(uint64_t input, uint64_t *out);
bool vive_integer(uint64_t input, uint64_t *out);
bool vive_joined_literal(uint64_t input, uint64_t *out);
bool vive_looped(uint64_t input, uint64_t *out);
bool vive_float_bits(uint64_t input, uint64_t *out);
bool vive_double_bits(uint64_t input, uint64_t *first, uint64_t *second);
bool vive_windowed(const uint8_t *data, size_t length, uint64_t count, uint64_t *out);
bool vive_byte_alias(uint8_t *data, size_t length, uint64_t value, uint64_t *out);
bool vive_record_words(uint64_t input, uint64_t *out);
bool vive_field_snapshot(uint64_t input, uint64_t *out);
bool vive_layout_and_local(uint64_t input, uint64_t *out);
bool vive_counted_prefix(uint64_t stop, uint64_t *out);
bool vive_weight_sum(uint64_t count, uint64_t *out);
bool vive_recover_state(uint64_t value, uint64_t *out);
bool vive_borrowed(uint64_t value, uint64_t *out);
bool vive_foreign_inputs(uint64_t value, uint64_t *out);
bool vive_forwarded_inputs(uint64_t value, uint64_t *out);
bool vive_repeated_float(uint64_t value, uint64_t *out);
bool vive_advance(uint64_t mirror, uint64_t pos, uint64_t flag, uint64_t *staged);
bool vive_value_mixed(uint64_t seed, uint64_t *out);
bool vive_value_alias(uint64_t seed, uint64_t *out);
bool vive_value_loop(uint64_t seed, uint64_t *out);
bool vive_value_generic(uint64_t seed, uint64_t *out);

static unsigned provider_calls;

bool vive_probe_words(uint64_t first, uint64_t second, uint64_t tag, uint64_t *out) {
    assert(first == second && tag == 43);
    ++provider_calls;
    *out = first + second + tag;
    return (first & 1) == 0;
}

bool vive_probe_f64(uint64_t first, uint64_t second, uint64_t *bits) {
    assert(first == second);
    *bits = first;
    return first != UINT64_MAX;
}

int main(void) {
    uint64_t observed = 7;
    assert(!vive_record_words(0, &observed) && observed == 7);
    assert(vive_record_words(UINT64_MAX, &observed) && observed == 31);
    assert(!vive_weight_sum(4, &observed) && observed == 31);
    assert(vive_weight_sum(3, &observed) && observed == 14);
    assert(vive_recover_state(0, &observed) && observed == 20);
    assert(vive_recover_state(9, &observed) && observed == 28);
    assert(vive_counted_prefix(0, &observed) && observed == 10);
    assert(vive_counted_prefix(2, &observed) && observed == 11);
    assert(vive_counted_prefix(4, &observed) && observed == 116);
    const uint64_t words[] = {0, 1, 2, 3, 7, 8, 1024, UINT64_MAX};
    const uint64_t sentinel = 19;
    for (size_t i = 0; i < sizeof words / sizeof *words; i++) {
        uint64_t n = words[i], out = sentinel;
        assert(vive_joined_literal(n, &out) && out == n + 11);
        assert(vive_field_snapshot(n, &out) && out == 3 * n + 3);
        assert(vive_layout_and_local(n, &out) && out == 2 * n + 8);
        assert(vive_dynamic_state(n, &out) && out == 6 + 2 * n);
        out = sentinel;
        assert(vive_repeated(n, &out) == (n != 0));
        assert(out == (n ? 1 : sentinel));
        out = sentinel;
        assert(vive_mixed_divisor(n, &out) == (n != 0));
        assert(out == (n ? n / 2 + 1 : sentinel));
        assert(vive_integer(n, &out) && out == (n == UINT64_MAX));
        assert(vive_looped(n, &out) && out == 0);
        assert(vive_foreign_inputs(n, &out) && out == ((n & 1) ? n : 3 * n + 43));
        out = sentinel;
        assert(vive_forwarded_inputs(n, &out) == ((n & 1) == 0));
        assert(out == ((n & 1) ? sentinel : 2 * n + 43));
        assert(vive_value_mixed(n, &out) && out == 256 * n + 11 + ((n & 1) ? 0 : n + 7));
        assert(vive_value_alias(n, &out) && out == 18 * n + 87);
        assert(vive_value_loop(n, &out) && out == (n & 7) + 5);
        assert(vive_value_generic(n, &out) && out == 2 * n + 11);
        out = sentinel;
        assert(vive_advance(n, 10, n & 1, &out) == ((n & 1) == 0));
        assert(out == ((n & 1) ? sentinel : n + 7));
    }
    assert(provider_calls == 2 * (sizeof words / sizeof *words));

    const uint64_t keys[] = {0, 4, 5, 6, UINT64_MAX};
    for (size_t i = 0; i < sizeof keys / sizeof *keys; ++i) {
        uint64_t k = keys[i], out = sentinel, order = (k >= 5) + (k > 5);
        assert(vive_borrowed(k, &out) == (k != UINT64_MAX));
        assert(out == (k == UINT64_MAX ? sentinel : 4*k + 2*(8*order + (k == 5) + 1)));
    }

    const uint64_t sums[][2] = {
        {0, 0}, {0x80000000, 0x80000000}, {0x40000000, 0x40800000}, {0x7f800000, 0x7f800000}
    };
    uint64_t out = sentinel;
    for (size_t i = 0; i < sizeof sums / sizeof *sums; i++) {
        assert(vive_float_bits(sums[i][0], &out) && out == sums[i][1]);
    }
    out = sentinel;
    assert(!vive_float_bits(UINT64_MAX, &out) && out == sentinel);

    const uint64_t encodings[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x7ff0000000000000),
        UINT64_C(0x7ff0000000000042), UINT64_C(0x7ff8000000000123), UINT64_MAX
    };
    for (size_t i = 0; i < sizeof encodings / sizeof *encodings; i++) {
        uint64_t a = sentinel, b = sentinel;
        assert(vive_double_bits(encodings[i], &a, &b));
        assert(a == encodings[i] && b == encodings[i]);
        a = sentinel;
        bool accepted = encodings[i] != UINT64_MAX;
        assert(vive_repeated_float(encodings[i], &a) == accepted);
        assert(a == (accepted ? encodings[i] : sentinel));
    }

    const uint8_t bytes[8] = {0};
    for (size_t length = 0; length <= sizeof bytes; length++) {
        for (uint64_t count = 0; count <= sizeof bytes + 1; count++) {
            out = sentinel;
            assert(vive_windowed(bytes, length, count, &out) == (count <= length));
            assert(out == (count <= length ? 3 * count : sentinel));
        }
    }
    uint8_t pixels[] = {38, 39};
    assert(vive_byte_alias(pixels, 2, 1, &out));
    assert(out == 1 && pixels[0] == 38 && pixels[1] == 1);
    out = sentinel;
    assert(!vive_byte_alias(pixels, 1, 1, &out));
    assert(out == sentinel && pixels[0] == 38 && pixels[1] == 1);
    puts("Scalar, dynamic writeback, floating-point, window, byte-alias and foreign calls passed");
}
