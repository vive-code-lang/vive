/* Compare the four checked DSP exports with the original pinned FFmpeg implementation. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "config.h"
#include "libavcodec/vp3dsp.h"
#include "vp3_dsp_vive.h"

static unsigned seed = 0x38e5e1;
static uint32_t draw(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

static void pack(uint8_t *p, unsigned n, int big, uint32_t x)
{
    for (unsigned b = 0; b < n; b++) p[big ? n - 1 - b : b] = x >> (b * 8);
}

static void same(const char *op, int trial, const void *expected, const void *actual, size_t size)
{
    const uint8_t *a = expected, *b = actual;
    for (size_t i = 0; i < size; i++)
        if (a[i] != b[i]) {
            fprintf(stderr, "%s trial %d byte %zu expected %u got %u\n", op, trial, i, a[i], b[i]);
            exit(1);
        }
}

static void transforms(VP3DSPContext *d)
{
    void (*native[])(uint8_t *, ptrdiff_t, int16_t *) = {
        d->idct_put, d->idct_add, ff_vp3dsp_idct10_put, ff_vp3dsp_idct10_add, d->idct_dc_add };
    for (int i = 0; i < 4096; i++) {
        _Alignas(32) int16_t original[64], block[64];
        _Alignas(32) uint8_t input[320], expected[320], checked[320];
        int pitch = (1 + draw() % 4) * 8, stride = i & 1 ? -pitch : pitch;
        int origin = stride < 0 ? 7 * pitch : 0, mode = i % 5;
        for (int j = 0; j < 320; j++) input[j] = draw();
        for (int j = 0; j < 64; j++) {
            uint16_t x = draw();
            switch ((i / 10) % 5) {
            case 0: original[j] = j == (i % 64) ? (int16_t)x : 0; break;
            case 1: original[j] = (j / 8 + j % 8 < 4) ? (int16_t)x : 0; break;
            case 2: original[j] = x % 1001 - 500; break;
            case 3: original[j] = x & 1 ? INT16_MIN : INT16_MAX; break;
            default: original[j] = (int16_t)x;
            }
        }
        memcpy(block, original, sizeof(block));
        memcpy(expected, input, sizeof(input));
        native[mode](expected + 32 + origin, stride, block);
        for (int big = 0; big < 2; big++) {
            uint8_t wire[144], after[144];
            memset(wire, 0xb5, sizeof(wire));
            memcpy(after, wire, sizeof(wire));
            for (int j = 0; j < 64; j++) {
                pack(wire + 8 + 2*j, 2, big, (uint16_t)original[j]);
                pack(after + 8 + 2*j, 2, big, (uint16_t)block[j]);
            }
            memcpy(checked, input, sizeof(input));
            if (!vive_vp3_idct(checked + 32, 7*pitch + 8, origin, stride,
                               wire + 8, 128, mode, big)) exit(2);
            same("idct pixels", i, expected, checked, sizeof(checked));
            same("idct coefficients", i, after, wire, sizeof(wire));
        }
    }
}

static void edges(VP3DSPContext *d)
{
    int native[264];
    void (*filters[])(uint8_t *, ptrdiff_t, int *) = {
        d->v_loop_filter, d->h_loop_filter, ff_vp3dsp_v_loop_filter_12, ff_vp3dsp_h_loop_filter_12 };
    for (int limit = 0; limit < 128; limit++) {
        memset(native, 0xac, sizeof(native));
        ff_vp3dsp_set_bounding_values(native, limit);
        for (int big = 0; big < 2; big++) {
            _Alignas(32) uint8_t bounds[264*4], after[264*4];
            unsigned lanes = ARCH_X86 ? 4 : 2;
            memset(bounds, 0xac, sizeof(bounds));
            for (int j = 0; j < 264; j++) pack(after + 4*j, 4, big, native[j]);
            if (!vive_vp3_bounds(bounds, (256 + lanes)*4, limit, ARCH_X86 ? 0x20002 : 0x02020202,
                                 lanes, big)) exit(2);
            same("bounds", limit, after, bounds, sizeof(bounds));
            for (int trial = 0; trial < 32; trial++) {
                _Alignas(32) uint8_t expected[24 * 32], checked[sizeof(expected)];
                int mode = trial % 4, stride = trial & 4 ? -32 : 32;
                int n = mode < 2 ? 8 : 12;
                int across = mode & 1 ? 1 : stride, along = mode & 1 ? stride : 1;
                int origin = (stride < 0 ? 17 : 5) * 32 + 8;
                for (size_t j = 0; j < sizeof(expected); j++)
                    expected[j] = trial & 8 ? draw() : ((draw() & 1) ? 255 : 0);
                memcpy(checked, expected, sizeof(expected));
                filters[mode](expected + origin, stride, native + 127);
                if (!vive_vp3_filter(checked, sizeof(checked), bounds, 256 * 4, origin,
                                     across, along, n, big)) exit(2);
                same("loop filter", limit*32 + trial, expected, checked, sizeof(checked));
            }
        }
    }
}

static void average(VP3DSPContext *d)
{
    for (int t = 0; t < 256; t++) {
        _Alignas(32) uint8_t a[384], b[384], expected[384], checked[384];
        for (int i = 0; i < 384; i++) { a[i] = draw(); b[i] = draw(); expected[i] = draw(); }
        memcpy(checked, expected, sizeof(expected));
        int h = t % 11, pitch = (1 + draw()%4)*8, stride = t & 1 ? -pitch : pitch;
        int origin = 8 + (stride < 0 && h ? (h-1)*pitch : 0);
        const uint8_t *second = t & 2 ? b : a + 1;
        d->put_no_rnd_pixels_l2(expected + origin, a + origin, second + origin, stride, h);
        if (!vive_vp3_average(checked, sizeof(checked), a, sizeof(a), second, sizeof(b)-1,
                              origin, stride, h)) exit(2);
        same("prediction", t, expected, checked, sizeof(expected));
    }
}

int main(void)
{
    VP3DSPContext dsp;
    ff_vp3dsp_init(&dsp);
    transforms(&dsp);
    edges(&dsp);
    average(&dsp);
    puts("8192 transforms, 256 filter tables, 8192 edges and 256 predictions matched");
    return 0;
}
