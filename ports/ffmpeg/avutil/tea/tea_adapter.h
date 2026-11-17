/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifdef VIVE_TEA_LOCAL
#include VIVE_TEA_LOCAL
#else
#include "vive_tea.h"
#endif
#include "overlap_view.h"

static void ff_tea_key(uint8_t *ctx, size_t size, const uint8_t *key,
                       int big, int tea, int rounds)
{
    FFViveOverlapView v = ff_vive_overlap_view(key, 16, ctx, size);
    vive_av_tea_key(ctx, size, v.prefix, v.before, v.suffix, v.after,
                    v.middle, v.shared, big, HAVE_BIGENDIAN, tea, (uint32_t)rounds);
}

typedef struct FFTeaSpan {
    const uint8_t *address;
    size_t size, at;
} FFTeaSpan;

/* Assign compact offsets to the union of the key, input block, output block
 * and IV. Bytes at the same native address get the same checked place. */
static size_t ff_tea_place(FFTeaSpan span[4])
{
    unsigned order[4] = { 0, 1, 2, 3 };
    uintptr_t end = 0;
    size_t used = 0;
    for (int i = 1; i < 4; i++) {
        int j = i;
        while (j && (uintptr_t)span[order[j - 1]].address > (uintptr_t)span[i].address) {
            order[j] = order[j - 1];
            j--;
        }
        order[j] = i;
    }
    for (int i = 0; i < 4; i++) {
        FFTeaSpan *s = &span[order[i]];
        uintptr_t start = (uintptr_t)s->address;
        if (!s->size)
            continue;
        s->at = start < end ? used - (end - start) : used;
        used = FFMAX(used, s->at + s->size);
        end = FFMAX(end, start + s->size);
    }
    return used;
}

static void ff_tea_block_alias(const uint8_t *ctx, size_t size, uint8_t *dst,
                               const uint8_t *src, uint8_t *iv, int decrypt, int xtea, int big)
{
    /* AVTEA has sixteen uint32_t key slots and one int round count. XTEA
     * reads only the first four slots. Each other span is one cipher block. */
    uint8_t arena[sizeof(uint32_t[16]) + sizeof(int) + 3 * 8];
    FFTeaSpan s[4] = {{ctx, size}, {src, 8}, {dst, 8}, {iv, iv ? 8 : 0}};
    size_t length = ff_tea_place(s);
    memcpy(arena + s[0].at, ctx, size);
    memcpy(arena + s[1].at, src, 8);
    if (iv)
        memcpy(arena + s[3].at, iv, 8);
    vive_av_tea_blocks(arena, length, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
                       s[1].at, 8, s[2].at, s[0].at, s[3].at, 1,
                       1, iv != NULL, decrypt != 0, xtea, big, HAVE_BIGENDIAN);
    memcpy(dst, arena + s[2].at, 8);
    if (iv)
        memcpy(iv, arena + s[3].at, 8);
}

static void ff_tea_blocks(const uint8_t *ctx, size_t size, uint8_t *dst, const uint8_t *src,
                          int count, uint8_t *iv, int decrypt, int xtea, int big)
{
    size_t bytes = (size_t)count * 8, chain = iv ? 8 : 0;
    if (!count)
        return;
    if (ff_vive_overlap_view(ctx, size, dst, bytes).shared ||
        ff_vive_overlap_view(ctx, size, iv, chain).shared ||
        ff_vive_overlap_view(src, bytes, iv, chain).shared ||
        ff_vive_overlap_view(iv, chain, dst, bytes).shared) {
        for (int i = 0; i < count; i++, src += 8, dst += 8)
            ff_tea_block_alias(ctx, size, dst, src, iv, decrypt, xtea, big);
    } else {
        FFViveOverlapView v = ff_vive_overlap_view(src, bytes, dst, bytes);
        vive_av_tea_blocks(dst, bytes, iv, chain, ctx, size, v.prefix, v.before, v.suffix, v.after,
                           v.middle, v.shared, 0, 0, 0, 0, count, iv != NULL, decrypt != 0,
                           xtea, big, HAVE_BIGENDIAN);
    }
}
