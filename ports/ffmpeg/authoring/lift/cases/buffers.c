/* Exercise the ordinary stock functions through their public C entry points. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/fixed_dsp.h"
#include "libavutil/mem.h"
#include "libavutil/rc4.h"
#include "checked.h"
#include "layout.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "%d: %s\n", __LINE__, #expr); exit(1); } } while (0)
#define SPAN(a) (uint8_t *)(a), sizeof(a)
#define SAME(a, b) CHECK(!memcmp(a, b, sizeof(a)))

static void rc4(int big)
{
    AVRC4 stock = {0}, checked = {0};
    uint8_t key[256], input[600], left[600], right[600];
    uint64_t rc;
    for (int i = 0; i < 256; i++) key[i] = (uint8_t)(i * 29 + 3);
    for (int i = 0; i < 600; i++) input[i] = (uint8_t)(i * 17);
    const int sizes[] = {1, 8, 40, 128, 2048};
    for (unsigned i = 0; i < sizeof(sizes)/sizeof(*sizes); i++) {
        int status = av_rc4_init(&stock, key, sizes[i], 0);
        CHECK(vive_rc4_key((uint8_t *)&checked, sizeof(checked), SPAN(key), sizes[i], 0, big, &rc));
        CHECK((uint64_t)(int64_t)status == rc);
        CHECK(!memcmp(&stock, &checked, sizeof(stock)));
    }
    for (int n = 0; n < 513; n = n ? n * 2 : 1) {
        memcpy(left, input, sizeof(left));
        memcpy(right, input, sizeof(right));
        av_rc4_crypt(&stock, left, input, n, NULL, 1);
        CHECK(vive_rc4_xor((uint8_t *)&checked, sizeof(checked), SPAN(right), SPAN(input), n, 1, big));
        SAME(left, right);
        av_rc4_crypt(&stock, left, NULL, n, NULL, 0);
        CHECK(vive_rc4_stream((uint8_t *)&checked, sizeof(checked), SPAN(right), n, 0, big));
        SAME(left, right);
        for (int delta = -3; delta <= 3; delta++) {
            av_rc4_crypt(&stock, left + 8, left + 8 + delta, n, NULL, 1);
            CHECK(vive_rc4_xor_inside((uint8_t *)&checked, sizeof(checked), SPAN(right),
                                      n, 1, 8, 8 + delta, big));
            SAME(left, right);
        }
        CHECK(!memcmp(&stock, &checked, sizeof(stock)));
    }

    struct { AVRC4 state; uint8_t extra[256]; } a = {0}, b = {0};
    uint8_t *pa = (uint8_t *)&a, *pb = (uint8_t *)&b;
    for (int i = 0; i < (int)sizeof(a); i++) pa[i] = pb[i] = (uint8_t)i;
    CHECK(av_rc4_init(&a.state, pa + 5, 128, 0) == 0);
    CHECK(vive_rc4_key_inside(pb, sizeof(b), 128, 0, 0, 5, big, &rc) && rc == 0);
    CHECK(!memcmp(&a, &b, sizeof(a)));
    av_rc4_crypt(&a.state, pa + 23, pa + 18, 320, NULL, 1);
    CHECK(vive_rc4_all_inside(pb, sizeof(b), 320, 1, 0, 23, 18, big));
    CHECK(!memcmp(&a, &b, sizeof(a)));
}

static void fixed_dsp(int big)
{
    _Alignas(32) int32_t a[64], b[64], win[128], x[192], y[192], x2[64], y2[64];
    _Alignas(32) int16_t xs[128], ys[128];
    for (int i = 0; i < 64; i++) {
        a[i] = ((i * 53327) % 65537 - 32768) * 1024;
        b[i] = ((i * 1051) % 60509 - 30254) * 1536;
        win[i] = 15031091 - i * 756023;
        win[127-i] = -12092453 + i * 533133;
    }
    av_force_cpu_flags(0);
    AVFixedDSPContext *f = avpriv_alloc_fixed_dsp(1);
    CHECK(f);
    for (int n = 16; n <= 64; n *= 2) {
        memset(x, 0x45, sizeof(x));
        memcpy(y, x, sizeof(x));
        f->vector_fmul(x, a, b, n);
        CHECK(vive_fixed_fmul(SPAN(y), SPAN(a), SPAN(b), n, big));
        SAME(x, y);
        f->vector_fmul_add(x, a, b, win, n);
        CHECK(vive_fixed_add(SPAN(y), SPAN(a), SPAN(b), SPAN(win), n, big));
        SAME(x, y);
        f->vector_fmul_reverse(x, a, b, n);
        CHECK(vive_fixed_reverse(SPAN(y), SPAN(a), SPAN(b), n, big));
        SAME(x, y);
        f->vector_fmul_window(x, a, b, win, n);
        CHECK(vive_fixed_window(SPAN(y), SPAN(a), SPAN(b), SPAN(win), n, big));
        SAME(x, y);
        for (int shift = 0; shift <= 13; shift++) {
            memset(xs, 0x31, sizeof(xs));
            memcpy(ys, xs, sizeof(xs));
            f->vector_fmul_window_scaled(xs, a, b, win, n, shift);
            CHECK(vive_fixed_scaled(SPAN(ys), SPAN(a), SPAN(b), SPAN(win), n, shift, big));
            SAME(xs, ys);
        }
        uint64_t value;
        CHECK(vive_fixed_dot(SPAN(a), SPAN(b), n, big, &value));
        CHECK(value == (uint64_t)(int64_t)f->scalarproduct_fixed(a, b, n));
        memcpy(x, a, sizeof(a)); memcpy(y, x, sizeof(x));
        memcpy(x2, b, sizeof(b)); memcpy(y2, x2, sizeof(x2));
        f->butterflies_fixed(x, x2, n);
        CHECK(vive_fixed_butterflies(SPAN(y), SPAN(y2), n, big));
        SAME(x, y); SAME(x2, y2);
        for (int delta = -1; delta <= 1; delta++) {
            for (int k = 0; k < 192; k++) x[k] = y[k] = a[k % 64];
            f->vector_fmul_reverse(x + 8, x + 8 + delta, x + 32, n);
            CHECK(vive_fixed_reverse_inside(SPAN(y), n, 32, 4 * (8 + delta), 128, big));
            SAME(x, y);
        }
        for (int k = 0; k < 192; k++) x[k] = y[k] = b[k % 64];
        f->vector_fmul_window(x, x, x+n, win, n);
        CHECK(vive_fixed_window_inside(SPAN(y), SPAN(win), n, 0, 0, 4 * n, big));
        SAME(x, y);
    }
    /* The target's byte order is a property of the exposed view. */
    uint8_t a_be[64], b_be[64], result_be[64];
    f->vector_fmul(x, a, b, 16);
    for (int i = 0; i < 64; i++) {
        unsigned shift = 24 - 8 * (i % 4);
        a_be[i] = (uint32_t)a[i / 4] >> shift;
        b_be[i] = (uint32_t)b[i / 4] >> shift;
    }
    CHECK(vive_fixed_fmul(SPAN(result_be), SPAN(a_be), SPAN(b_be), 16, 1));
    for (int i = 0; i < 64; i++)
        CHECK(result_be[i] == (uint8_t)((uint32_t)x[i / 4] >> (24 - 8 * (i % 4))));
    av_free(f);
}

void check_blocks(int big);

int main(void)
{
    const uint16_t endian = 1;
    int big = *(const uint8_t *)&endian == 0;
    struct Lanes s = {{{1, 3, 5, 7}, {9, 11, 13, 15}}, 0x12345678};
    uint64_t value = 9;
    CHECK(vive_lane((uint8_t *)&s, sizeof(s), 1, 3, big, &value) && value == 15);
    CHECK(!vive_lane((uint8_t *)&s, sizeof(s), 0, 4, big, &value) && value == 15);
    CHECK(!vive_lane((uint8_t *)&s, sizeof(s), 2, 0, big, &value) && value == 15);
    CHECK(vive_missing_lane(0, 4, big, &value) && value == 17);
    for (int64_t a = -17; a <= 17; a++)
        for (int64_t b = -7; b <= 7; b++) {
            int64_t outputs[2] = {0};
            if (b) {
                CHECK(vive_signed_results(a, b, SPAN(outputs), big));
                CHECK(outputs[0] == a / b && outputs[1] == a % b);
            } else {
                CHECK(!vive_signed_results(a, b, SPAN(outputs), big));
            }
        }
    check_blocks(big);
    rc4(big);
    fixed_dsp(big);
    puts("native public RC4 state/stream and all seven portable fixed-DSP workers match");
    return 0;
}
