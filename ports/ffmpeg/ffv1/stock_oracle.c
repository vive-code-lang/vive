/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdint.h>
#include <string.h>
#include "libavutil/internal.h"
#include "libavcodec/put_golomb.h"
#include "libavcodec/golomb.h"
#include "libavcodec/ffv1.h"
/* The runner extracts these complete, unmodified static symbol functions
 * from the pinned stock source; no checked decoder or encoder is linked here. */
#include "stock_symbols.h"

int ffv1_reference_put(VlcState *state, int value, int bits, uint8_t *out)
{
    PutBitContext pb;
    uint8_t packet[64] = {0};
    init_put_bits(&pb, packet, sizeof(packet));
    put_vlc_symbol(&pb, state, value, bits);
    int n = put_bits_count(&pb);
    flush_put_bits(&pb);
    memcpy(out, packet, (n+7)/8);
    return n;
}

int ffv1_reference_get(VlcState *state, const uint8_t *data, int n, int start, int stop, int bits, int *used)
{
    uint8_t packet[64 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    GetBitContext gb;
    memcpy(packet, data, n);
    if (init_get_bits(&gb, packet, stop) < 0)
        return INT_MIN;
    skip_bits_long(&gb, start);
    int value = get_vlc_symbol(&gb, state, bits);
    *used = get_bits_count(&gb) - start;
    return value;
}
