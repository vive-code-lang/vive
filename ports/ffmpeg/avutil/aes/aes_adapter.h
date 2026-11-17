/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_AES_LOCAL
#include VIVE_AES_LOCAL
#else
#include "vive_aes.h"
#endif

#include "overlap_view.h"

#define AES_WORK_BYTES (sizeof(((AVAES *)0)->round_key) + sizeof(((AVAES *)0)->state))

/* Only host address placement occurs here. Surface reads, updates, and
 * publishes the context, output and IV in their original order. */
static void aes_alias_block(AVAES *ctx, uint8_t *dst, const uint8_t *src,
                            uint8_t *iv, int rounds, int decrypt)
{
    uint8_t arena[AES_WORK_BYTES + 3 * 16];
    FFViveBlockSpan s[4] = {{(uint8_t *)ctx, AES_WORK_BYTES}, {src, 16},
                            {dst, 16}, {iv, iv ? 16 : 0}};
    size_t used = ff_vive_place_block(s);
    memcpy(arena + s[0].at, ctx, AES_WORK_BYTES);
    memcpy(arena + s[1].at, src, 16);
    if (iv)
        memcpy(arena + s[3].at, iv, 16);
    av_assert0(vive_av_aes_aliased(arena, used, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
               s[0].at, s[1].at, 0, s[2].at, s[3].at, 1, iv != NULL,
               rounds, ctx->rounds, decrypt));
    memcpy(ctx, arena + s[0].at, AES_WORK_BYTES);
    memcpy(dst, arena + s[2].at, 16);
    if (iv)
        memcpy(iv, arena + s[3].at, 16);
}

static void aes_blocks(AVAES *ctx, uint8_t *dst, const uint8_t *src, int count,
                       uint8_t *iv, int rounds, int decrypt)
{
    if (!count)
        return;
    size_t bytes = (size_t)count * 16, chain = iv ? 16 : 0;
    uint8_t *state = (uint8_t *)ctx;
    if (ff_vive_overlap_view(src, bytes, state, sizeof(*ctx)).shared ||
        ff_vive_overlap_view(state, sizeof(*ctx), dst, bytes).shared ||
        ff_vive_overlap_view(state, sizeof(*ctx), iv, chain).shared ||
        ff_vive_overlap_view(src, bytes, iv, chain).shared ||
        ff_vive_overlap_view(iv, chain, dst, bytes).shared) {
        for (int i = 0; i < count; i++)
            aes_alias_block(ctx, dst + 16 * (size_t)i, src + 16 * (size_t)i, iv, rounds, decrypt);
        return;
    }
    FFViveOverlapView v = ff_vive_overlap_view(src, bytes, dst, bytes);
    av_assert0(vive_av_aes_blocks(state, AES_WORK_BYTES, dst, bytes, iv, chain,
               v.prefix, v.before, v.suffix, v.after, 0, v.middle, v.shared, 0, 0,
               count, iv != NULL, rounds, ctx->rounds, decrypt));
}

static void aes_encrypt(AVAES *ctx, uint8_t *dst, const uint8_t *src, int count,
                        uint8_t *iv, int rounds)
{
    aes_blocks(ctx, dst, src, count, iv, rounds, 0);
}

static void aes_decrypt(AVAES *ctx, uint8_t *dst, const uint8_t *src, int count,
                        uint8_t *iv, int rounds)
{
    aes_blocks(ctx, dst, src, count, iv, rounds, 1);
}

int av_aes_init(AVAES *ctx, const uint8_t *key, int key_bits, int decrypt)
{
    uint8_t snapshot[32];
    ctx->rounds = (key_bits >> 5) + 6;
    ctx->crypt = decrypt ? aes_decrypt : aes_encrypt;
#if ARCH_X86 && HAVE_X86ASM
    ff_init_aes_x86(ctx, decrypt);
#endif
    size_t size = key_bits == 128 || key_bits == 192 || key_bits == 256 ? key_bits / 8 : 0;
    if (size)
        memcpy(snapshot, key, size);
    return vive_av_aes_schedule((uint8_t *)ctx, AES_WORK_BYTES, snapshot, size, key_bits, decrypt)
           ? 0 : AVERROR(EINVAL);
}
