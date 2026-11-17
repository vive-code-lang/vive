/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the actual pinned encoder filter, including its private history. */
#include "mpegaudioenc.c"
#include "filter.h"
#include <stdio.h>

static void put16(uint8_t *dst, unsigned i, int value, unsigned big)
{
    uint16_t u = (uint16_t)value;
    dst[2 * i + big] = u;
    dst[2 * i + !big] = u >> 8;
}

static uint32_t word(const uint8_t *src, unsigned i, unsigned width, unsigned big)
{
    uint32_t v = 0;
    src += width * i;
    for (unsigned j = 0; j < width; ++j)
        v |= (uint32_t)src[big ? width - 1 - j : j] << (8 * j);
    return v;
}

static unsigned random_word(unsigned *state)
{
    unsigned x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return *state = x;
}

static int input(unsigned frame, unsigned i, unsigned ch, unsigned *rng)
{
    switch (frame % 8) {
    case 0: return 0;
    case 1: return ch ? 32767 : -32768;
    case 2: return ch ? -32768 : 32767;
    case 3: return ((i + ch) & 1) ? 32767 : -32768;
    case 4: return (i % 32 == ch || i == 511 || i == 512) ? 32767 : 0;
    case 5: return (int)((i * (117 + ch * 92) + frame) & 65535) - 32768;
    default: return (int)(random_word(rng) >> 16) - 32768;
    }
}

static unsigned compare(unsigned channels, unsigned big, unsigned warm)
{
    MpegAudioContext stock = { 0 };
    AVCodecContext av = { .priv_data = &stock, .bit_rate = 192000, .sample_rate = 48000,
                          .ch_layout.nb_channels = channels };
    uint8_t history[2][8192], bank[1024], pcm[1152*2*2], output[4608], scratch[384];
    short samples[1152*2];
    uint64_t offset[2] = { 0 };
    unsigned rng = 0xd9235e0b + channels;
    if (mpa_encode_init(&av) < 0) return 0;
    for (unsigned i = 0; i < 512; ++i)
        put16(bank, i, stock.filter_bank[i], big);
    for (unsigned ch = 0; ch < channels; ++ch) {
        if (warm) offset[ch] = stock.samples_offset[ch] = 32 + 32 * ch;
        for (unsigned i = 0; i < 4096; ++i) {
            stock.samples_buf[ch][i] = warm ? (int)(random_word(&rng) >> 16) - 32768 : 0;
            put16(history[ch], i, stock.samples_buf[ch][i], big);
        }
    }
    for (unsigned frame = 0; frame < 32; ++frame) {
        for (unsigned i = 0; i < 1152; ++i)
            for (unsigned ch = 0; ch < channels; ++ch) {
                unsigned at = i * channels + ch;
                samples[at] = input(frame, i, ch, &rng);
                put16(pcm, at, samples[at], big);
            }
        for (unsigned ch = 0; ch < channels; ++ch) {
            filter(&stock, ch, samples + ch, channels);
            if (!vive_mp2_filter_channel(pcm, 2304 * channels, bank, sizeof(bank),
                    history[ch], sizeof(history[ch]), output, sizeof(output), scratch, sizeof(scratch),
                    channels, ch, offset[ch], big, &offset[ch]) ||
                offset[ch] != (unsigned)stock.samples_offset[ch]) {
                fprintf(stderr, "cursor mismatch, frame %u channel %u\n", frame, ch);
                return 0;
            }
            for (unsigned i = 0; i < 1152; ++i) {
                int ref = stock.sb_samples[ch][i / 384][i / 32 % 12][i % 32];
                if (word(output, i, 4, big) != (uint32_t)ref) {
                    fprintf(stderr, "subband mismatch, frame %u channel %u slot %u band %u (%08x != %08x)\n",
                            frame, ch, i / 32, i % 32, word(output, i, 4, big), (uint32_t)ref);
                    return 0;
                }
            }
            for (unsigned i = 0; i < 4096; ++i)
                if (word(history[ch], i, 2, big) != (uint16_t)stock.samples_buf[ch][i]) {
                    fprintf(stderr, "history mismatch, frame %u channel %u index %u\n", frame, ch, i);
                    return 0;
                }
        }
    }
    return 32 * channels;
}

int main(void)
{
    unsigned calls = 0;
    for (unsigned channels = 1; channels <= 2; ++channels)
        for (unsigned big = 0; big <= 1; ++big)
            for (unsigned warm = 0; warm <= 1; ++warm) {
                unsigned n = compare(channels, big, warm);
                if (!n) return 1;
                calls += n;
            }
    printf("{\"channel_frames\":%u,\"subband_words\":%u,\"history_words\":%u,\"byte_orders\":2}\n",
           calls, calls * 1152, calls * 4096);
    return 0;
}
