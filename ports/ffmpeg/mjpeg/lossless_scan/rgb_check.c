/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the original registered scan and the checked scan under identical
 * entropy events. Real file decoding is exercised separately through ffmpeg. */
#include <stdio.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavcodec/mjpegdec.h"
#include "libavcodec/mjpeg.h"

typedef struct {
    unsigned seed, period, restart_calls, delta_calls, eof, fail_restart, fail_delta;
} Events;
static Events *events;

static int restart_event(MJpegDecodeContext *s, int *hit)
{
    unsigned n = events->restart_calls++;
    *hit = !n || (events->period && n % events->period == 0);
    return n == events->fail_restart ? AVERROR(EIO) : 0;
}

static int delta_event(MJpegDecodeContext *s, int table, int *delta)
{
    unsigned n = events->delta_calls++;
    unsigned value = (n * 2654435761U + events->seed * 1013904223U) ^ (table * 4099U);
    *delta = (int)((value >> 12) & 65535) - 32768;
    return n == events->fail_delta ? AVERROR_INVALIDDATA : 0;
}

#define ff_mjpeg_handle_restart restart_event
#define mjpeg_decode_dc delta_event
#define get_bits_left(gb) (events->restart_calls == events->eof ? 0 : 32)
#define ljpeg_decode_rgb_scan stock_rgb_scan
#include "stock_rgb.inc"
#undef ljpeg_decode_rgb_scan
#include "ljpeg_rgb_adapter.h"

typedef struct {
    uint16_t ring[16][4];
    uint8_t pixels[16 * 128];
    int result, restart_count;
    Events trace;
} Result;

static void exercise(unsigned i, int stock, Result *out)
{
    static const unsigned depths[] = {8, 9, 10, 12, 16};
    unsigned mode = i % 9, width = 1 + (i / 9) % 13, rows = 1 + (i / 17) % 7;
    int bayer = mode >= 7, total = bayer ? mode - 6 : mode >= 4 ? 4 : 3;
    unsigned components = 1 + (i / 5) % total;
    int flip = i & 1, fields = (i >> 1) & 1;
    AVFrame frame = {0};
    AVCodecContext codec = {0};
    MJpegDecodeContext s = {0};
    for (size_t n = 0; n < sizeof(out->ring) / sizeof(uint16_t); n++)
        ((uint16_t *)out->ring)[n] = (uint16_t)(n * 977 + i);
    memset(out->pixels, 0x69, sizeof(out->pixels));
    out->trace = (Events){.seed = i, .period = (i / 4) % 13,
                          .eof = i % 13 == 0 ? width : UINT_MAX,
                          .fail_restart = i % 17 == 0 ? width + 1 : UINT_MAX,
                          .fail_delta = i % 19 == 0 ? width * components / 2 : UINT_MAX};
    events = &out->trace;
    s.avctx = &codec;
    s.picture_ptr = &frame;
    s.nb_components = total;
    s.nb_components_sos = components;
    s.Ss = (i / 7) % 11;
    s.Al = (i / 11) % 4;
    s.bits = depths[(i / 3) % 5];
    s.bayer = bayer;
    s.rct = mode == 1 || mode == 5;
    s.pegasus_rct = mode == 2;
    s.h_max = s.v_max = s.lossless = 1;
    s.mb_width = bayer ? width * components : width;
    s.mb_height = rows;
    for (int c = 0; c < components; c++)
        s.comp_index[c] = s.dc_index[c] = (c + (i / 8)) % total;
    s.ljpeg_buffer = out->ring;
    s.ljpeg_buffer_size = sizeof(out->ring);
    s.restart_count = 73;
    frame.linesize[0] = flip ? -128 : 128;
    s.interlaced = fields;
    s.bottom_field = (i >> 2) & 1;
    s.linesize[0] = frame.linesize[0] * (1 + fields);
    frame.data[0] = out->pixels + (flip ? (rows * (1 + fields) - 1) * 128 : 0);
    out->result = stock ? stock_rgb_scan(&s) : ljpeg_decode_rgb_scan(&s);
    out->restart_count = s.restart_count;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    unsigned ok = 0, refused = 0;
    for (unsigned i = 0; i < 8192; i++) {
        Result original = {0}, selected = {0};
        exercise(i, 1, &original);
        exercise(i, 0, &selected);
        if (memcmp(&original, &selected, sizeof(original))) {
            fprintf(stderr, "case %u, status %d / %d, deltas %u / %u\n",
                    i, original.result, selected.result, original.trace.delta_calls, selected.trace.delta_calls);
            return 1;
        }
        if (original.result < 0) refused++;
        else ok++;
    }
    printf("%u successful scans, %u refusals, complete row buffers and entropy traces matched\n", ok, refused);
    return 0;
}
