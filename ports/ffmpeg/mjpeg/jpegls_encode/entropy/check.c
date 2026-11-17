/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the original encoder and its checked replacements at each symbol. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
/* Instantiate the two stock PutBitContext word sizes without changing the
 * platform headers or the ABI of any FFmpeg library call. */
#include "config.h"
#include "libavutil/common.h"
#include "libavutil/intreadwrite.h"
#if ARCH_X86_64
#define JLS_PLATFORM_X86_64 1
#else
#define JLS_PLATFORM_X86_64 0
#endif
#undef ARCH_X86_64
#define ARCH_X86_64 JLS_64BIT_CACHE
#include "libavcodec/put_bits.h"
#undef ARCH_X86_64
#define ARCH_X86_64 JLS_PLATFORM_X86_64
#define ff_jpegls_encoder original_encoder
#include "libavcodec/jpeglsenc.c"
#undef ff_jpegls_encoder
#define ls_encode_regular checked_regular
#define ls_encode_runterm checked_interrupt
#define ls_encode_run checked_run
#include "jls_write_adapter.h"
#undef ls_encode_regular
#undef ls_encode_runterm
#undef ls_encode_run

static unsigned seed = 0x4721;
static unsigned sample(void)
{
    seed = 1664525 * seed + 1013904223;
    return seed >> 8;
}

static void compare(const JLSState *a, const JLSState *b, PutBitContext pa, PutBitContext pb,
                    unsigned start)
{
    int bits = put_bits_count(&pa);
    assert(bits == put_bits_count(&pb));
    flush_put_bits(&pa);
    uint64_t written;
    assert(vive_jls_write_finish(pb.buf_ptr, pb.buf_end - pb.buf_ptr, BUF_BITS,
                                 pb.bit_buf, pb.bit_left, &written));
    assert(pa.buf_ptr - pa.buf == (pb.buf_ptr - pb.buf) + (ptrdiff_t)written);
    assert(!memcmp(pa.buf + start, pb.buf + start, (bits + 7) / 8 - start));
    assert(!memcmp(a, b, sizeof(*a)));
}

int main(void)
{
    static const int depths[] = { 2, 5, 8, 12, 16 };
    static const int resets[] = { 3, 7, 64, 255 };
    unsigned symbols = 0, total_bits = 0;
    for (unsigned d = 0; d < FF_ARRAY_ELEMS(depths); d++)
    for (unsigned near = 0; near <= 3; near++)
    for (unsigned r = 0; r < FF_ARRAY_ELEMS(resets); r++) {
        uint8_t original[8192], selected[8192];
        JLSState stock = { .bpp = depths[d], .near = near, .reset = resets[r] };
        PutBitContext a, b;
        ff_jpegls_reset_coding_parameters(&stock, 0);
        ff_jpegls_init_state(&stock);
        JLSState vive = stock;
        init_put_bits(&a, original, sizeof(original));
        init_put_bits(&b, selected, sizeof(selected));
        for (unsigned i = 0; i < 512; i++) {
            unsigned start = put_bits_count(&a) / 8;
            unsigned roll = sample();
            if (i % 8 == 7) {
                unsigned index = (i / 8) % 32;
                unsigned unit = 1U << ff_log2_run[index];
                int length = unit - 1 + roll % 3;
                int component = i % 3;
                int trail = (roll >> 8) & 1;
                stock.run_index[component] = vive.run_index[component] = index;
                ls_encode_run(&stock, &a, length, component, trail);
                checked_run(&vive, &b, length, component, trail);
            } else if (i % 3 == 0) {
                int kind = (roll >> 9) & 1;
                int error = roll % stock.range;
                if (error >= (stock.range + 1) / 2)
                    error -= stock.range;
                if (kind && !error)
                    error = -1;
                int exponent = sample() % FFMIN(16, stock.limit - 1);
                ls_encode_runterm(&stock, &a, kind, error, exponent);
                checked_interrupt(&vive, &b, kind, error, exponent);
            } else {
                int q = i % 7 ? 1 : roll % 365;
                int error = (int)(roll % (stock.range * 2 - 1)) - stock.range + 1;
                ls_encode_regular(&stock, &a, q, error);
                checked_regular(&vive, &b, q, error);
            }
            compare(&stock, &vive, a, b, start);
            symbols++;
        }
        total_bits += put_bits_count(&a);
    }
    printf("%d-bit cache, %u symbols, %u bits matched the full adaptive state and output at each symbol\n",
           BUF_BITS, symbols, total_bits);
    return 0;
}
