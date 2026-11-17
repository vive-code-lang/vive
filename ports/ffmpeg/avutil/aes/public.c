#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/aes.h"
#include "libavutil/aes_internal.h"
#include "libavutil/cpu.h"
#include "libavutil/mem.h"

extern const int checked_av_aes_size;
AVAES *checked_av_aes_alloc(void);
int checked_av_aes_init(AVAES *, const uint8_t *, int, int);
void checked_av_aes_crypt(AVAES *, uint8_t *, const uint8_t *, int, uint8_t *, int);

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "%d: %s\n", __LINE__, #x); exit(1); } } while (0)

static void vector(int bits, const uint8_t *expected)
{
    uint8_t key[32], pt[16], output[16];
    AVAES *ctx = checked_av_aes_alloc();
    CHECK(ctx);
    for (int i = 0; i < 32; i++) key[i] = i;
    for (int i = 0; i < 16; i++) pt[i] = 17*i;
    CHECK(!checked_av_aes_init(ctx, key, bits, 0));
    checked_av_aes_crypt(ctx, output, pt, 1, NULL, 0);
    CHECK(!memcmp(output, expected, sizeof(output)));
    CHECK(!checked_av_aes_init(ctx, key, bits, 1));
    checked_av_aes_crypt(ctx, output, output, 1, NULL, 1);
    CHECK(!memcmp(output, pt, sizeof(output)));
    av_free(ctx);
}

static void vectors(void)
{
    /* FIPS 197 Appendix C, the same plaintext under each key size. */
    const uint8_t expected[][16] = {
        {0x69,0xc4,0xe0,0xd8,0x6a,0x7b,0x04,0x30,0xd8,0xcd,0xb7,0x80,0x70,0xb4,0xc5,0x5a},
        {0xdd,0xa9,0x7c,0xa4,0x86,0x4c,0xdf,0xe0,0x6e,0xaf,0x70,0xa0,0xec,0x0d,0x71,0x91},
        {0x8e,0xa2,0xb7,0xca,0x51,0x67,0x45,0xbf,0xea,0xfc,0x49,0x90,0x4b,0x49,0x60,0x89},
    };
    for (int i = 0; i < 3; i++) vector(128 + i*64, expected[i]);
}

static int differential(void)
{
    uint8_t key[32], original[192], checked[192];
    AVAES *a = av_aes_alloc(), *b = checked_av_aes_alloc();
    CHECK(a && b && av_aes_size == checked_av_aes_size);
    for (int i = 0; i < 32; i++) key[i] = i*109+77;
    for (int invalid = -1; invalid <= 258; invalid += 7)
        if (invalid != 128 && invalid != 192 && invalid != 256)
            CHECK(av_aes_init(a, NULL, invalid, 0) == checked_av_aes_init(b, NULL, invalid, 0));
    int cases = 0;
    for (int bits = 128; bits <= 256; bits += 64) for (int dir = 0; dir < 2; dir++) {
        for (int n = 0; n <= 4; n++) for (int delta = -17; delta <= 17; delta++)
            for (int mode = 0; mode <= 2; mode++) {
                CHECK(!av_aes_init(a, key, bits, dir) && !checked_av_aes_init(b, key, bits, dir));
                CHECK(!memcmp(a, b, offsetof(AVAES, crypt)));
                for (int i = 0; i < 192; i++) original[i] = checked[i] = 197*i+i/7;
                int from = 48 + delta, to = 48, iv = 144;
                /* When IV aliases data, keep the operation's memcpy source and
                 * destination disjoint. The other pair can share live bytes. */
                if (mode == 2) {
                    from = dir ? 0 : 96;
                    to = dir ? 96 : 0;
                    iv = 98;
                }
                av_aes_crypt(a, original+to, original+from, n, mode ? original+iv : NULL, !dir);
                checked_av_aes_crypt(b, checked+to, checked+from, n, mode ? checked+iv : NULL, !dir);
                CHECK(!memcmp(original, checked, sizeof(original)));
                CHECK(!memcmp(a, b, offsetof(AVAES, crypt)));
                cases++;
            }
    }
    av_free(a); av_free(b);
    return cases;
}

static int context_aliases(void)
{
    /* Signed offsets are relative to the context. Cover live key and scratch
     * bytes while keeping memcpy's explicit CBC source/destination disjoint. */
    static const int spans[][4] = {
        {-32, 345, 240, 1}, {350, 240, -24, 1}, {250, 315, 16, 1},
        {250, 316, 256, 1}, {85, 145, 32, 3}, {310, 16, 208, 3},
        {197, 195, 32, 3}, {80, 83, 345, 2}, {350, 248, 32, 1},
        {72, 324, 256, 1}, {239, 226, 345, 2}
    };
    size_t total = 512;
    uint8_t *original = av_malloc(total), *checked = av_malloc(total);
    CHECK(original && checked);
    int cases = 0;
    for (int bits = 128; bits <= 256; bits += 64) for (int dir = 0; dir < 2; dir++)
        for (unsigned i = 0; i < sizeof(spans)/sizeof(*spans); i++) {
            const int *p = spans[i];
            int copied = dir ? p[0] : p[1];
            if (copied < p[2] + 16 && p[2] < copied + 16*p[3])
                continue;
            for (unsigned j = 0; j < total; j++) original[j] = checked[j] = (uint8_t)(j * 131 + 23*i);
            uint8_t *a = original + 64, *b = checked + 64;
            int key = 64 + ((13*i) % 120);
            CHECK(!av_aes_init((AVAES *)a, a + key, bits, dir));
            CHECK(!checked_av_aes_init((AVAES *)b, b + key, bits, dir));
            av_aes_crypt((AVAES *)a, a+p[1], a+p[0], p[3], a+p[2], dir);
            checked_av_aes_crypt((AVAES *)b, b+p[1], b+p[0], p[3], b+p[2], dir);
            size_t fn = 64 + offsetof(AVAES, crypt), after = fn + sizeof(((AVAES *)0)->crypt);
            CHECK(!memcmp(original, checked, fn));
            CHECK(!memcmp(original+after, checked+after, total-after));
            cases++;
        }
    av_free(original); av_free(checked);
    return cases;
}

int main(void)
{
    av_force_cpu_flags(0);
    vectors();
    int n = differential();
    n += context_aliases();
    int native = 0;
    AVAES *ctx = checked_av_aes_alloc();
    uint8_t key[32] = {0};
    CHECK(ctx);
    for (int bits = 128; bits <= 256; bits += 64) for (int dir = 0; dir < 2; dir++) {
        av_force_cpu_flags(0);
        CHECK(!checked_av_aes_init(ctx, key, bits, dir));
        void (*software)(AVAES *, uint8_t *, const uint8_t *, int, uint8_t *, int) = ctx->crypt;
        av_force_cpu_flags(-1);
        CHECK(!checked_av_aes_init(ctx, key, bits, dir));
        native += ctx->crypt != software;
    }
    av_free(ctx);
    av_force_cpu_flags(-1);
    vectors();
    printf("FIPS 197 at all three key sizes and %d stock AES state/stream traces matched; "
           "%d of six callbacks switched to native acceleration\n", n, native);
    return 0;
}
