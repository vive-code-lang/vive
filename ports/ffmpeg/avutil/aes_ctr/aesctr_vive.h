/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aesctr.h>
#include "libavutil/avassert.h"
#include "overlap_view.h"

typedef struct AVAESCTR {
    DECLARE_ALIGNED(8, uint8_t, counter)[16];
    DECLARE_ALIGNED(8, uint8_t, encrypted_counter)[16];
    int block_offset;
    AVAES aes;
} AVAESCTR;
#define VCTR_BYTES (offsetof(AVAESCTR, block_offset) + sizeof(int))
#define VCTR_STATE(a) (uint8_t *)(a), VCTR_BYTES

struct AVAESCTR *av_aes_ctr_alloc(void) { return av_mallocz(sizeof(AVAESCTR)); }
void av_aes_ctr_free(struct AVAESCTR *a) { av_free(a); }
const uint8_t *av_aes_ctr_get_iv(struct AVAESCTR *a) { return a->counter; }

bool ff_vctr_encrypt(uint64_t cipher, uint64_t x, uint64_t y, uint64_t *a, uint64_t *b)
{
    uint8_t input[16], output[16];
    AV_WL64(input, x);
    AV_WL64(input + 8, y);
    av_aes_crypt((AVAES *)(uintptr_t)cipher, output, input, 1, NULL, 0);
    *a = AV_RL64(output);
    *b = AV_RL64(output + 8);
    return true;
}

void av_aes_ctr_set_iv(AVAESCTR *a, const uint8_t *iv)
{
    av_assert0(vive_ctr_set(VCTR_STATE(a), AV_RB64(iv), 0, HAVE_BIGENDIAN));
}

void av_aes_ctr_set_full_iv(AVAESCTR *a, const uint8_t *iv)
{
    av_assert0(vive_ctr_set(VCTR_STATE(a), AV_RB64(iv), AV_RB64(iv + 8), HAVE_BIGENDIAN));
}

void av_aes_ctr_set_random_iv(AVAESCTR *a)
{
    uint32_t iv[2];
    iv[0] = av_get_random_seed();
    iv[1] = av_get_random_seed();
    av_aes_ctr_set_iv(a, (const uint8_t *)iv);
}

int av_aes_ctr_init(AVAESCTR *a, const uint8_t *key)
{
    av_aes_init(&a->aes, key, 128, 0);
    av_assert0(vive_ctr_set(VCTR_STATE(a), 0, 0, HAVE_BIGENDIAN));
    return 0;
}

void av_aes_ctr_increment_iv(AVAESCTR *a)
{
    av_assert0(vive_ctr_increment(VCTR_STATE(a), HAVE_BIGENDIAN));
}

void av_aes_ctr_crypt(AVAESCTR *a, uint8_t *dst, const uint8_t *src, int count)
{
    if (count <= 0) return;
    const unsigned width = HAVE_FAST_64BIT ? 8 : 4;
    uint64_t used;
    if (ff_vive_overlap_view(src, count, VCTR_STATE(a)).shared ||
        ff_vive_overlap_view(VCTR_STATE(a), dst, count).shared) {
        while (count) {
            size_t n = FFMIN(count, 16);
            uint8_t arena[VCTR_BYTES + 2 * 16];
            FFViveBlockSpan spans[4] = {{VCTR_STATE(a)}, {src,n}, {dst,n}, {NULL,0}};
            size_t size = ff_vive_place_block(spans);
            memcpy(arena + spans[0].at, a, VCTR_BYTES);
            memcpy(arena + spans[1].at, src, n);
            av_assert0(vive_ctr_context_block(arena, size, NULL, 0, NULL, 0, NULL, 0,
                                             spans[0].at, spans[1].at, spans[2].at, 0, 0, n,
                                             (uintptr_t)&a->aes, width, HAVE_BIGENDIAN, &used));
            memcpy(a, arena + spans[0].at, VCTR_BYTES);
            memcpy(dst, arena + spans[2].at, used);
            src += used;
            dst += used;
            count -= used;
        }
        return;
    }
    FFViveOverlapView in = ff_vive_overlap_view(src, count, dst, count);
    av_assert0(vive_ctr_stream(VCTR_STATE(a), dst, count, in.prefix, in.before, in.suffix, in.after,
                               0, 0, 0, in.middle, in.shared, count, (uintptr_t)&a->aes, width,
                               HAVE_BIGENDIAN, &used));
}
#undef VCTR_STATE
#undef VCTR_BYTES
