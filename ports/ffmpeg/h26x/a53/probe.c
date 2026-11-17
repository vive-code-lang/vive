/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/atsc_a53.h"
#include "libavcodec/defs.h"
#include "libavutil/mem.h"

static void show(int ret, const uint8_t *data, size_t size)
{
    printf("%d %zu ", ret, size);
    for (size_t i = 0; i < size; i++)
        printf("%02x", data[i]);
    putchar('\n');
}

static void packet(uint8_t *input, int size, int limited, int shared)
{
    AVBufferRef *cc = av_buffer_alloc(11);
    memset(cc->data, 0xa5, cc->size);
    AVBufferRef *peer = shared ? av_buffer_ref(cc) : NULL;
    if (limited)
        av_max_alloc(3);
    int ret = ff_parse_a53_cc(&cc, input, size);
    av_max_alloc(INT_MAX);
    show(ret, cc->data, cc->size);
    if (peer)
        show(0, peer->data, peer->size);
    av_buffer_unref(&peer);
    av_buffer_unref(&cc);
}

int main(void)
{
    uint8_t input[110 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    for (unsigned i = 2; i < 110; i++)
        input[i] = (uint8_t)(i * 19);
    for (int flags = 0; flags < 256; flags++) {
        int n = 3 * (flags & 31);
        int sizes[] = { -1, 0, 1, 2, 3, n + 2, n + 3, n + 4, n + 5, 109 };
        input[1] = flags;
        for (int tag = 2; tag <= 3; tag++) {
            input[0] = tag;
            for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); i++)
                packet(input, sizes[i], 0, flags & 1);
        }
        if (flags & 64)
            packet(input, 109, 1, 1);
    }
    AVFrame *frame = av_frame_alloc();
    for (int size = -2; size < 101; size++) {
        av_frame_remove_side_data(frame, AV_FRAME_DATA_A53_CC);
        if (size >= 0) {
            AVFrameSideData *sd = av_frame_new_side_data(frame, AV_FRAME_DATA_A53_CC, size);
            memcpy(sd->data, input, size);
        }
        for (int p = 0; p <= 21; p += 7) {
            size_t wire_size = 444;
            void *wire = (void *)(uintptr_t)1;
            int ret = ff_alloc_a53_sei(size == -2 ? NULL : frame, p, &wire, &wire_size);
            printf("%zu ", wire_size);
            show(ret, wire, wire ? wire_size + p : 0);
            av_free(wire);
        }
    }
    av_frame_free(&frame);
    return ferror(stdout) != 0;
}
