/* Exhaust the scalar domain with the unmodified stock FFmpeg PNG row routine. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/png.h"

bool vive_surface_paeth(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_core_paeth(uint64_t, uint64_t, uint64_t, uint64_t *);

int main(void)
{
    PNGDSPContext dsp = { 0 };
    ff_pngdsp_init(&dsp);
    uint8_t prev[64] = { 0 }, residual[64] = { 0 }, pixels[64] = { 0 };
    const uint64_t sentinel = UINT64_C(0xc0decafe5eedbeef);
    unsigned valid = 0, refused = 0;
    for (int c = 0; c < 256; ++c)
        for (int b = 0; b < 256; ++b)
            for (int a = 0; a < 256; ++a) {
                /* Reconstruct left=a from residual[0] and the previous corner.
                 * A zero residual[1] then exposes the selected predictor byte. */
                prev[0] = c;
                prev[1] = b;
                residual[0] = a - c;
                ff_png_filter_row(&dsp, pixels, 4, residual, prev, 2, 1);
                uint64_t surface = sentinel, core = sentinel;
                if (!vive_surface_paeth(a, b, c, &surface) || !vive_core_paeth(a, b, c, &core) ||
                    pixels[0] != a || pixels[1] != surface || core != surface) {
                    fprintf(stderr, "Paeth mismatch at %d %d %d\n", a, b, c);
                    return 1;
                }
                ++valid;
            }
    const uint64_t outside[] = {256, 257, 510, UINT32_MAX, UINT64_C(1) << 32,
                                UINT64_C(1) << 63, UINT64_MAX};
    for (int arg = 0; arg < 3; ++arg) {
        for (unsigned j = 0; j < sizeof outside / sizeof *outside; ++j) {
            uint64_t v[3] = {15, 0, 255};
            v[arg] = outside[j];
            uint64_t a = sentinel, b = sentinel;
            assert(!vive_surface_paeth(v[0], v[1], v[2], &a) && a == sentinel);
            assert(!vive_core_paeth(v[0], v[1], v[2], &b) && b == sentinel);
            ++refused;
        }
    }
    printf("{\"stock_ffmpeg_core_surface_triples\":%u,\"refused_per_entry\":%u}\n", valid, refused);
}
