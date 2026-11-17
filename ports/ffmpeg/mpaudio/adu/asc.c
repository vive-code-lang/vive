/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the two consumed AudioSpecificConfig fields with FFmpeg's general parser. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "host.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/mpeg4audio.h"

typedef struct Admission {
    ViveMpaPacketHost host;
    unsigned mask, sync;
} Admission;

static void report(ViveMpaPacketHost *h, unsigned reason, int detail) {}
static void clone_member(ViveMpaPacketHost *h, unsigned i) {}

static int start(ViveMpaPacketHost *h, unsigned frames, unsigned mask, unsigned routes, unsigned sync)
{
    Admission *a = (Admission *)h;
    a->mask = mask;
    a->sync = sync;
    return 0;
}

static void compare(const uint8_t *bytes, int length)
{
    static const ViveAduOps ops = { .packet.report = report, .start = start, .clone_member = clone_member };
    static const unsigned layouts[] = { 0, AV_CH_LAYOUT_MONO, AV_CH_LAYOUT_STEREO, AV_CH_LAYOUT_SURROUND,
        AV_CH_LAYOUT_4POINT0, AV_CH_LAYOUT_5POINT0, AV_CH_LAYOUT_5POINT1, AV_CH_LAYOUT_7POINT1 };
    MPEG4AudioConfig cfg = {0};
    Admission a = { { &ops.packet }, 0, 0 };
    uint64_t status;
    if (length >= 2)
        avpriv_mpeg4audio_get_config2(&cfg, bytes, length, 1, NULL);
    assert(vive_mpa_adu_open((uintptr_t)&a, bytes, length, &status));
    if (cfg.chan_config && cfg.chan_config <= 7) {
        assert(status == 0);
        assert(a.mask == layouts[cfg.chan_config]);
        assert(a.sync == (cfg.sample_rate < 16000 ? 0xffe00000 : 0xfff00000));
    } else {
        assert((int64_t)status == AVERROR_INVALIDDATA && !a.mask);
    }
}

int main(void)
{
    uint8_t data[32 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    uint32_t state = 809;
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i <= 65535; ++i) {
        data[0] = i >> 8;
        data[1] = i;
        compare(data, 2);
    }
    for (unsigned i = 0; i < 32768; ++i) {
        int n = i % 33;
        memset(data, 0, sizeof(data));
        for (int j = 0; j < n; ++j) {
            state = 1664525 * state + 1013904223;
            data[j] = state >> 24;
        }
        compare(data, n);
    }
    puts("98304 ASC inputs matched the stock parser");
}
