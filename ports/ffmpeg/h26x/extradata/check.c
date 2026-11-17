/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/mem.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/h264.h"
#include "libavcodec/h264_parse.h"
#include "libavcodec/h264_ps.h"
#include "libavcodec/h2645_parse.h"
#include "avc_extra_adapter.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned cases, range_errors, retained_parameters;

static int same_sets(const H264ParamSets *a, const H264ParamSets *b)
{
    for (int i = 0; i < MAX_SPS_COUNT; i++) {
        const SPS *x = a->sps_list[i], *y = b->sps_list[i];
        if (!!x != !!y)
            return 0;
        if (x && (x->sps_id != y->sps_id || x->mb_width != y->mb_width ||
                  x->mb_height != y->mb_height || x->data_size != y->data_size ||
                  memcmp(x->data, y->data, x->data_size)))
            return 0;
    }
    for (int i = 0; i < MAX_PPS_COUNT; i++) {
        const PPS *x = a->pps_list[i], *y = b->pps_list[i];
        if (!!x != !!y)
            return 0;
        if (x && (x->pps_id != y->pps_id || x->sps_id != y->sps_id ||
                  x->data_size != y->data_size || memcmp(x->data, y->data, x->data_size)))
            return 0;
    }
    return 1;
}

static void compare(const uint8_t *data, int size, int flags, int require_sets)
{
    H264ParamSets x = {0}, y = {0};
    int xa = 23, ya = 23, xw = 6, yw = 6;
    AVCodecContext *cx = avcodec_alloc_context3(NULL), *cy = avcodec_alloc_context3(NULL);
    int xs = ff_h264_decode_extradata(data, size, &x, &xa, &xw, flags, cx);
    int ys = ff_vive_h264_extradata(data, size, &y, &ya, &yw, flags, cy);
    if (xs != ys || xa != ya || xw != yw || !same_sets(&x, &y) ||
        (require_sets && (!x.sps_list[0] || !x.pps_list[0]))) {
        fprintf(stderr, "case %u length %d: return %d/%d, avc %d/%d, width %d/%d\n",
                cases, size, xs, ys, xa, ya, xw, yw);
        exit(1);
    }
    retained_parameters += x.sps_list[0] != NULL;
    range_errors += xs == AVERROR(ERANGE);
    ff_h264_ps_uninit(&x);
    ff_h264_ps_uninit(&y);
    avcodec_free_context(&cx);
    avcodec_free_context(&cy);
    cases++;
}

int main(void)
{
    /* 16x16 baseline SPS/PPS in FFmpeg's AVC configuration record. */
    const uint8_t config[] = {
        1, 66, 0xc0, 10, 0xff, 0xe1, 0, 6, 0x67, 0x42, 0xc0, 0x0a, 0xda, 0x79,
        1, 0, 4, 0x68, 0xce, 0x3c, 0x80,
    };
    const uint8_t annexb[] = { 0,0,1,0x67,0x42,0xc0,0x0a,0xda,0x79, 0,0,1,0x68,0xce,0x3c,0x80 };
    uint8_t *data = av_mallocz(65548 + AV_INPUT_BUFFER_PADDING_SIZE);
    av_log_set_level(AV_LOG_QUIET);
    compare(NULL, -1, 0, 0);
    compare(NULL, 3, 0, 0);
    for (int strict = 0; strict <= 1; strict++) {
        int flags = strict ? AV_EF_EXPLODE : 0;
        memset(data, 0, 64 + AV_INPUT_BUFFER_PADDING_SIZE);
        memcpy(data, annexb, sizeof(annexb));
        compare(data, sizeof(annexb), flags, 1);
        for (int width = 1; width <= 4; width++) {
            for (int size = 0; size <= sizeof(config); size++) {
                memset(data, 0, sizeof(config) + AV_INPUT_BUFFER_PADDING_SIZE);
                memcpy(data, config, size);
                data[4] = 0xfc | (width - 1);
                compare(data, size, flags, size == sizeof(config));
            }
        }
        for (int i = 0; i < sizeof(config); i++)
            for (int bit = 0; bit < 8; bit++) {
                memset(data, 0, sizeof(config) + AV_INPUT_BUFFER_PADDING_SIZE);
                memcpy(data, config, sizeof(config));
                data[i] ^= 1 << bit;
                compare(data, sizeof(config), flags, 0);
            }
        /* Invalid PPS requests an unescaped retry, including the exact
         * INT16_MAX-derived size limit on either side of FFmpeg's check. */
        for (int length = 21790; length <= 21808; length++) {
            memset(data, 0, length + 12 + AV_INPUT_BUFFER_PADDING_SIZE);
            data[0] = 1;
            data[5] = 0xe0;
            data[6] = 1;
            data[7] = length >> 8;
            data[8] = length;
            data[9] = 0x68;
            data[10] = 0xc0;
            compare(data, length + 9, flags, 0);
        }
    }
    av_free(data);
    printf("%u extradata cases match stock; %u retain SPS 0, %u return ERANGE\n",
           cases, retained_parameters, range_errors);
    return !retained_parameters || !range_errors;
}
