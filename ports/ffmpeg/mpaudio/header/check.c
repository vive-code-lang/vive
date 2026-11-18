/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpegaudiodecheader.h"
#include "libavutil/log.h"

bool vive_mpa_valid_header(uint64_t);
int stock_fields(MPADecodeHeader *, uint32_t);
int stock_values(uint32_t, int *, int *, int *, int *, enum AVCodecID *);

typedef struct {
    int rate, channels, samples, bitrate;
    enum AVCodecID codec;
} Values;

int stock_alloc_table(int bitrate, int channels, int frequency, int lsf);
int ff_mpa_l2_select_table(int bitrate, int channels, int frequency, int lsf);

static unsigned compare_allocation(void)
{
    static const int rates[] = {0, 24000, 32000, 44100, 48000, 96000};
    static const int channels[] = {-2, -1, 1, 2, 3, 16};
    unsigned cases = 0;
    for (int bitrate = -320; bitrate <= 640; ++bitrate)
    for (unsigned r = 0; r < sizeof(rates) / sizeof(*rates); ++r)
    for (unsigned c = 0; c < sizeof(channels) / sizeof(*channels); ++c)
    for (int lsf = 0; lsf <= 1; ++lsf) {
        int native = stock_alloc_table(bitrate, channels[c], rates[r], lsf);
        assert(ff_mpa_l2_select_table(bitrate, channels[c], rates[r], lsf) == native);
        ++cases;
    }
    return cases;
}

static char traces[2][384];
static size_t trace_lengths[2];
static unsigned selected, log_events;

static void start_trace(unsigned which)
{
    selected = which;
    trace_lengths[which] = 0;
}

static void log_event(void *ctx, int level, const char *format, va_list args)
{
    char *out = traces[selected];
    size_t at = trace_lengths[selected], limit = sizeof(traces[0]);
    assert(!ctx && level == AV_LOG_DEBUG && at < limit);
    /* Include the original format and the rendered bytes per callback. */
    at += snprintf(out + at, limit - at, "%s|", format);
    assert(at < limit);
    at += vsnprintf(out + at, limit - at, format, args);
    assert(at < limit);
    out[at++] = 0;
    trace_lengths[selected] = at;
    log_events += !selected;
}

static void compare_trace(void)
{
    assert(trace_lengths[0] == trace_lengths[1] &&
           !memcmp(traces[0], traces[1], trace_lengths[0]));
}

static unsigned accepted, free_format, invalid;

static void compare(uint32_t header)
{
    MPADecodeHeader stock, checked;
    memset(&stock, 0x5a, sizeof(stock));
    memcpy(&checked, &stock, sizeof(stock));
    start_trace(0);
    int result = stock_fields(&stock, header);
    assert(vive_mpa_valid_header(header) == (result >= 0));
    start_trace(1);
    assert(avpriv_mpegaudio_decode_header(&checked, header) == result);
    compare_trace();
    assert(!memcmp(&stock, &checked, sizeof(stock)));
    if (result == 0) ++accepted;
    else if (result == 1) ++free_format;
    else ++invalid;

    for (int adu = 0; adu < 2; ++adu) {
        Values a = {17, 19, 23, 29, adu ? AV_CODEC_ID_MP3ADU : AV_CODEC_ID_NONE};
        Values b = a;
        start_trace(0);
        int size = stock_values(header, &a.rate, &a.channels, &a.samples, &a.bitrate, &a.codec);
        start_trace(1);
        assert(ff_mpa_decode_header(header, &b.rate, &b.channels, &b.samples, &b.bitrate, &b.codec) == size);
        compare_trace();
        assert(a.rate == b.rate && a.channels == b.channels && a.samples == b.samples &&
               a.bitrate == b.bitrate && a.codec == b.codec);
    }
}

int main(void)
{
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(log_event);
    printf("%u MPEG Layer II allocation table selections\n", compare_allocation());
    /* Every combination of version, layer, CRC, bitrate, rate, padding, mode and extension. */
    for (uint32_t fields = 0; fields < (1u << 16); ++fields)
        compare(0xffe00000u | ((fields >> 4) << 9) | ((fields & 15) << 4));
    for (unsigned bit = 21; bit < 32; ++bit)
        compare(0xfffb9000u ^ (1u << bit));
    printf("%u valid, %u free-format, %u invalid header words\n", accepted, free_format, invalid);
    printf("%u ordered FFmpeg debug log callbacks\n", log_events);
}
