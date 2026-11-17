/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "overlap_view.h"
#include "vive_rc4.h"

int av_rc4_init(AVRC4 *r, const uint8_t *key, int key_bits, int decrypt)
{
    int bytes = key_bits / 8;
    size_t size = key_bits & 7 ? 0 : bytes > 0 ? FFMIN(bytes, 256) : 256;
    FFViveOverlapView v = ff_vive_overlap_view(key, size, r->state, sizeof(r->state));
    uint64_t x, y;
    if (!vive_av_rc4_key(r->state, sizeof(r->state), v.prefix, v.before, v.suffix,
                         v.after, v.middle, v.shared, key_bits, &x, &y))
        return AVERROR(EINVAL);
    r->x = x;
    r->y = y;
    return 0;
}

void av_rc4_crypt(AVRC4 *r, uint8_t *dst, const uint8_t *src, int count, uint8_t *iv, int decrypt)
{
    size_t bytes = FFMAX(count, 0), done = 0, state_at = 0, dst_at = 0;
    FFViveOverlapView cross = ff_vive_overlap_view(dst, bytes, r->state, sizeof(r->state));
    uint8_t *bank[2] = { r->state, dst };
    size_t size[2] = { sizeof(r->state), bytes };
    uint64_t x = r->x, y = r->y;

    if (cross.shared) {
        state_at = cross.before;
        dst_at = cross.middle;
        bank[0] = state_at ? dst : r->state;
        size[0] = FFMAX(state_at + sizeof(r->state), dst_at + bytes);
        bank[1] = NULL;
        size[1] = 0;
    }

    /* Split at transitions between read-only input and either writable span.
     * An overlapping input sees all preceding writes in this same call. */
    do {
        size_t n = bytes - done, src_at = 0;
        const uint8_t *input = src ? src + done : NULL;
        int source = input != NULL;
        for (int i = 0; input && i < 2; i++) {
            FFViveOverlapView part = ff_vive_overlap_view(input, n, bank[i], size[i]);
            if (!part.shared)
                continue;
            if (part.before) {
                n = part.before;
            } else {
                n = part.shared;
                source = 2 + i;
                src_at = part.middle;
                break;
            }
        }
        av_assert0(vive_av_rc4_stream(bank[0], size[0], bank[1], size[1],
                    source == 1 ? input : NULL, source == 1 ? n : 0,
                    state_at, dst_at + done, src_at, n, !!cross.shared, source, x, y, &x, &y));
        done += n;
    } while (done < bytes);
    r->x = x;
    r->y = y;
}
