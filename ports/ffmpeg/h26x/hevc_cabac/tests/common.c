/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Compile the real private VVC arithmetic routine and the shared codec
 * header from the selected FFmpeg source tree. The linker drops the
 * unrelated slice readers. */
#include "libavcodec/vvc/cabac.c"

enum Operation { INIT, DECISION, BYPASS, SIGN, TERMINATE, SKIP, VVC, NB_OPS };
static uint32_t counts[NB_OPS], at_end[NB_OPS];
static uint32_t generator = 0x68876745;

static uint32_t sample(void)
{
    generator ^= generator << 13;
    generator ^= generator >> 17;
    generator ^= generator << 5;
    return generator;
}

static void record(const uint8_t *base, const CABACContext *c, int run, int step,
                   enum Operation op, int result, int state, const VVCCabacState *s)
{
    const int32_t row[] = {run, step, op, result, c->low, c->range,
        (int)(c->bytestream_start - base), (int)(c->bytestream - base),
        (int)(c->bytestream_end - base), state, s->state[0], s->state[1],
        s->shift[0], s->shift[1]};
    fwrite(row, sizeof(row), 1, stdout);
    counts[op]++;
    at_end[op] += c->bytestream >= c->bytestream_end;
}

/* Sweep every probability and adaptation rate on both sides of each interval.
 * Initializing low adds 2 or 512. Subtracting the interval edge (range << 17)
 * preserves the low 16 bits. Normalization can shift their marker by at most
 * seven positions. If it leaves the low 16 bits, refill adds an odd word
 * shifted by ctz(low) - 16, restoring a marker in positions 0 to 6.
 * An exact edge therefore cannot be the input to a bin. The +/-0x8000
 * cases exercise the highest marker position on entry. */
static void probabilities(void)
{
    _Alignas(64) uint8_t data[128];
    for (unsigned i = 0; i < sizeof(data); i++)
        data[i] = sample();
    for (int rate = 0; rate < 16; rate++)
        for (int i = 0; i < 16384; i++) {
            VVCCabacState states[3] = {
                {{301, 7301}, {2, 5}},
                {{(i * 379 + rate) & 1023, i}, {2 + (rate >> 2), 5 + (rate >> 2) + (rate & 3)}},
                {{601, 9601}, {4, 8}},
            };
            const int range = 256 + i % 255;
            const int p = states[1].state[1] + (states[1].state[0] << 4);
            const int lps = ((range >> 5) * ((p & 16384 ? 32767 - p : p) >> 9) >> 1) + 4;
            const int edge = (range - lps) << 17;
            const int prefix[] = {edge - 1, edge + 1, edge - 0x8000, edge + 0x8000,
                                  0x200, (int)(sample() % (range << 17)) | 1};
            CABACContext c = {.low = prefix[i % FF_ARRAY_ELEMS(prefix)], .range = range, .bytestream_start = data,
                .bytestream = data + 4, .bytestream_end = data + 3 + i % 4};
            int bit = vvc_get_cabac(&c, states, 1);
            record(data, &c, rate, i, VVC, bit, 0, states + 1);
            if (states[0].state[0] != 301 || states[0].state[1] != 7301 ||
                states[2].state[0] != 601 || states[2].state[1] != 9601)
                exit(5);
        }
}

static void stream_operations(void)
{
    static const int signed_values[] = {0, 1, -1, 17, -127, 0x7fffffff, -0x7fffffff};
    for (int run = 0; run < 768; run++) {
        _Alignas(64) uint8_t data[256];
        const int length = run & 63;
        uint8_t *base = data + 4 + (run & 1);
        for (unsigned i = 0; i < sizeof(data); i++)
            data[i] = (run & 2) || (data + i < base + length) ? sample() : 0;
        CABACContext c;
        VVCCabacState s = {{sample() & 1023, sample() & 16383}, {3, 7}};
        uint8_t state = run & 127;
        int status = ff_init_cabac_decoder(&c, base, length);
        record(base, &c, run, -1, INIT, status, state, &s);
        if (status < 0)
            continue;
        for (int step = 0; step < 160; step++) {
            enum Operation op = 1 + sample() % (NB_OPS - 1);
            int result;
            switch (op) {
            case DECISION:
                switch (step % 3) {
                case 0: result = get_cabac_inline(&c, &state); break;
                case 1: result = get_cabac_noinline(&c, &state); break;
                default: result = get_cabac(&c, &state);
                }
                break;
            case BYPASS: result = get_cabac_bypass(&c); break;
            case SIGN: result = get_cabac_bypass_sign(&c, signed_values[sample() % 7]); break;
            case TERMINATE: result = get_cabac_terminate(&c); break;
            case SKIP: {
                const uint8_t *p = skip_bytes(&c, sample() % 6);
                result = p ? (int)(p - base) : -1;
                break;
            }
            case VVC: result = vvc_get_cabac(&c, &s, 0); break;
            default: abort();
            }
            record(base, &c, run, step, op, result, state, &s);
            if ((op == SKIP && result < 0) || (op == TERMINATE && result) ||
                c.bytestream - c.bytestream_end >= AV_INPUT_BUFFER_PADDING_SIZE - 2)
                break;
        }
    }
}

/* Exercise all byte-rewind states on either side of a truncated PCM skip,
 * including a failed reinitialization that has already changed the context. */
static void restarts(void)
{
    _Alignas(64) uint8_t data[128];
    for (unsigned i = 0; i < sizeof(data); i++)
        data[i] = i % 7 < 4 ? 255 : i * 11;
    VVCCabacState s = {0};
    int run = 0;
    for (int size = 0; size < 20; size++)
        for (int pos = 2; pos <= size + 3; pos++)
            for (int delta = pos >= 4 ? -2 : 0; delta <= size + 1; delta++) {
                const int lows[] = {0x200, 0x202, 0x201};
                for (int k = 0; k < 3; k++) {
                    CABACContext c = {.low = lows[k], .range = 509, .bytestream_start = data,
                        .bytestream = data + pos, .bytestream_end = data + size};
                    const uint8_t *result = skip_bytes(&c, delta);
                    record(data, &c, run++, delta, SKIP, result ? (int)(result - data) : -1, 0, &s);
                }
            }
}

int main(void)
{
    probabilities();
    stream_operations();
    restarts();
    for (int i = 0; i < NB_OPS; i++)
        fprintf(stderr, "%u %u\n", counts[i], at_end[i]);
    return ferror(stdout);
}
