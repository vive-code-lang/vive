/* Compare lifted round functions through the public FFmpeg block APIs. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/blowfish.h"
#include "libavutil/tea.h"
#include "libavutil/xtea.h"
#include "checked.h"

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "%d: %s\n", __LINE__, #expr); exit(1); } } while (0)
enum { TEA, XTEA, XTEA_LE };
typedef bool block(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t);
typedef bool block_iv(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                      uint8_t *, size_t, uint64_t);
typedef bool block_shared(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);

static void stock_crypt(int kind, void *ctx, uint8_t *dst, const uint8_t *src,
                        uint8_t *iv, int decrypt)
{
    if (kind == TEA)
        av_tea_crypt(ctx, dst, src, 1, iv, decrypt);
    else if (kind == XTEA)
        av_xtea_crypt(ctx, dst, src, 1, iv, decrypt);
    else
        av_xtea_le_crypt(ctx, dst, src, 1, iv, decrypt);
}

static int blowfish(int big)
{
    int comparisons = 0;
    for (unsigned seed = 1; seed < 10; seed++) {
        struct { AVBlowfish ctx; uint32_t extra[4]; } a = {0}, b = {0};
        uint8_t key[36];
        for (unsigned i = 0; i < sizeof(key); i++) key[i] = (uint8_t)(i * seed + 19);
        av_blowfish_init(&a.ctx, key, 4 * seed);
        memcpy(&b, &a, sizeof(b));
        for (unsigned trial = 0; trial < 32; trial++) {
            uint32_t l = seed * 0xdeadbeefU ^ trial, r = trial * 0x35e561d3U;
            uint32_t cl = l, cr = r;
            int decrypt = trial & 1;
            av_blowfish_crypt_ecb(&a.ctx, &l, &r, decrypt);
            CHECK(vive_lift_blowfish((uint8_t *)&b.ctx, sizeof(b.ctx), (uint8_t *)&cl, sizeof(cl),
                                     (uint8_t *)&cr, sizeof(cr), decrypt, big));
            CHECK(l == cl && r == cr);
            comparisons++;
        }
        /* Outputs remain live views even if they name the same word or a key
         * table cell. The C worker loads both inputs before it writes either. */
        uint32_t *left[] = {&a.extra[0], &a.ctx.p[3], &a.ctx.s[0][255]};
        uint32_t *right[] = {&a.extra[0], &a.ctx.s[3][7], &a.extra[3]};
        for (int i = 0; i < 3; i++) {
            size_t la = (uint8_t *)left[i] - (uint8_t *)&a;
            size_t ra = (uint8_t *)right[i] - (uint8_t *)&a;
            av_blowfish_crypt_ecb(&a.ctx, left[i], right[i], i & 1);
            CHECK(vive_lift_blowfish_alias((uint8_t *)&b, sizeof(b), i & 1, 0, la, ra, big));
            CHECK(!memcmp(&a, &b, sizeof(a)));
            comparisons++;
        }
    }
    return comparisons;
}

void check_blocks(int big)
{
    block *const crypt[] = {vive_lift_tea_crypt_ecb, vive_lift_xtea_crypt_ecb, vive_lift_xtea_le_crypt_ecb};
    block_iv *const cipher_iv[] = {vive_lift_tea_crypt_ecb_iv, vive_lift_xtea_crypt_ecb_iv, vive_lift_xtea_le_crypt_ecb_iv};
    block_shared *const shared[] = {vive_lift_tea_crypt_ecb_shared, vive_lift_xtea_crypt_ecb_shared, vive_lift_xtea_le_crypt_ecb_shared};
    const int rounds[] = {-3, 0, 1, 2, 15, 16, 31, 64, 127};
    int checked = 0;
    printf("%d stock Blowfish round comparisons matched\n", blowfish(big));
    for (int kind = TEA; kind <= XTEA_LE; kind++) {
        size_t size = kind == TEA ? (size_t)av_tea_size : sizeof(AVXTEA);
        uint8_t *original = av_malloc(size), *lifted = av_malloc(size);
        CHECK(original && lifted);
        for (unsigned r = 0; r < (kind == TEA ? sizeof(rounds)/sizeof(*rounds) : 1); r++) {
            uint8_t key[17], sample[24];
            for (unsigned i = 0; i < sizeof(key); i++) key[i] = (uint8_t)(17 * i + 47 * r);
            memset(original, 0x6d, size); memset(lifted, 0x6d, size);
            if (kind == TEA) {
                av_tea_init((void *)original, key+1, rounds[r]);
                CHECK(vive_lift_av_tea_init(lifted, size, key+1, 16, rounds[r], big));
            } else if (kind == XTEA) {
                av_xtea_init((void *)original, key+1);
                CHECK(vive_lift_av_xtea_init(lifted, size, key+1, 16, big));
            } else {
                av_xtea_le_init((void *)original, key+1);
                CHECK(vive_lift_av_xtea_le_init(lifted, size, key+1, 16, big));
            }
            CHECK(!memcmp(original, lifted, size)); checked++;
            for (int packet = 0; packet < 5; packet++)
                for (int d = 0; d < 2; d++) {
                    uint8_t lhs[24], rhs[24], iv[8], iv2[8];
                    for (unsigned i = 0; i < sizeof(sample); i++) sample[i] = (uint8_t)(197*i+packet);
                    memset(lhs, 15, sizeof(lhs)); memcpy(rhs, lhs, sizeof(rhs));
                    stock_crypt(kind, original, lhs+1, sample+3, NULL, d);
                    CHECK(crypt[kind](lifted, size, rhs+1, 8, sample+3, 8, d, big));
                    CHECK(!memcmp(lhs, rhs, sizeof(lhs))); checked++;
                    for (int at = 1; at <= 7; at += 3) {
                        memcpy(lhs, sample, sizeof(lhs)); memcpy(rhs, lhs, sizeof(rhs));
                        stock_crypt(kind, original, lhs+4, lhs+at, NULL, d);
                        CHECK(shared[kind](lifted, size, rhs, sizeof(rhs), d, 4, at, big));
                        CHECK(!memcmp(lhs, rhs, sizeof(lhs))); checked++;
                    }
                    if (d) {
                        memcpy(iv, key+4, 8); memcpy(iv2, iv, 8);
                        stock_crypt(kind, original, lhs, sample+3, iv, d);
                        CHECK(cipher_iv[kind](lifted, size, rhs, 8, sample+3, 8, d, iv2, 8, big));
                        CHECK(!memcmp(lhs, rhs, 8) && !memcmp(iv, iv2, 8)); checked++;
                    }
                }
        }
        av_free(lifted); av_free(original);
    }
    printf("%d packed TEA/XTEA key, ECB, overlapping and CBC-decryption comparisons matched\n", checked);
}
