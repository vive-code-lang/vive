/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/h264_parse.h"
#include "intra_modes_adapter.h"

static char message[160], original[sizeof(message)];

static void capture(void *ctx, int level, const char *format, va_list args)
{
    vsnprintf(message, sizeof(message), format, args);
}

int main(void)
{
    static const int bits[] = { 0x8000, 0x2000, 0x0800, 0x0080, 0x0020, 0x0008 };
    unsigned caches = 0, modes = 0;
    av_log_set_callback(capture);
    for (int endpoints = 0; endpoints < 128; endpoints++) {
        int top = endpoints & 64 ? 0x8000 : 0, left = 0;
        for (int i = 0; i < 6; i++)
            if (endpoints & (1 << i))
                left |= bits[i];
        for (int mode = -1; mode <= 6; mode++) {
            for (int chroma = 0; chroma < 2; chroma++) {
                message[0] = 0;
                int a = ff_h264_check_intra_pred_mode(NULL, top, left, mode, chroma);
                strcpy(original, message);
                message[0] = 0;
                int b = avc_intra_mode(NULL, top, left, mode, chroma);
                if (a != b || strcmp(message, original))
                    return 1;
                modes++;
            }
        }
        for (int first = 0; first < 12; first++) {
            for (int step = 0; step < 12; step++) {
                int8_t a[64], b[sizeof(a)];
                for (unsigned i = 0; i < sizeof(a); i++)
                    a[i] = b[i] = (first + step * i) % 12;
                message[0] = 0;
                int x = ff_h264_check_intra4x4_pred_mode(a, NULL, top, left);
                strcpy(original, message);
                message[0] = 0;
                int y = avc_intra4_modes(b + scan8[0], NULL, top, left);
                if (x != y || memcmp(a, b, sizeof(a)) || strcmp(message, original))
                    return 1;
                caches++;
            }
        }
    }
    printf("%u cache updates and %u scalar modes matched stock, including refusals\n", caches, modes);
    return 0;
}
