/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/mjpegdec.h"

static MJpegDecodeContext *visible;
static int slice_result;
static int slices;

static void log_event(void *ctx, int level, const char *fmt, va_list args)
{
    if (!visible)
        return;
    printf("L %d %d %d ", level, bytestream2_tell(&visible->gB), visible->nb_components_sos);
    vprintf(fmt, args);
}

static int slice(AVCodecContext *ctx, const uint8_t *buf, uint32_t n)
{
    printf("S %td %d %u ", buf - visible->gB.buffer_start, bytestream2_tell(&visible->gB), n);
    for (unsigned i = 0; i < n; i++)
        printf("%02x", buf[i]);
    printf("\n");
    slices++;
    return slice_result;
}

int main(void)
{
    const FFHWAccel accelerator = { .decode_slice = slice };
    static VLCElem table;
    static const uint8_t entropy[] = {17, 0xff, 0, 31, 0xff, 0xd0, 7, 0xff, 0xff, 0xd7,
                                      0xff, 0xff, 0xd9, 88, 89, 90};
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    if (!codec)
        return 1;
    codec->hwaccel = &accelerator.p;
    av_log_set_callback(log_event);
    unsigned accepted = 0, refused = 0;
    for (unsigned i = 0; i < 8192; i++) {
        MJpegDecodeContext s = {0};
        uint8_t data[100 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        unsigned total = 1 + (i / 5) % 4, count = 1 + (i / 7) % total;
        unsigned kind = i % 19, at = 3;
        s.avctx = codec;
        visible = &s;
        s.got_picture = kind != 0;
        s.nb_components = total;
        s.nb_components_sos = 77;
        s.width = 13 + i % 41;
        s.height = 7 + i % 37;
        s.mb_width = 93;
        s.mb_height = 57;
        s.progressive = (i / 7) & 1;
        s.lossless = (i / 11) & 1;
        s.ls = s.lossless && (i & 1);
        s.rgb = (i / 17) & 1;
        s.rct = (i / 29) & 1;
        s.pegasus_rct = (i / 31) & 1;
        s.bits = 8 + i % 9;
        s.h_max = s.v_max = 4;
        s.mjpb_skiptosod = kind == 16 ? -1 : (int)(i % 4);
        codec->codec_tag = i & 1 ? MKTAG('M','T','S','J') : 0;
        codec->codec_id = (i / 3) & 1 ? AV_CODEC_ID_MJPEG : AV_CODEC_ID_THP;
        codec->debug = i & 1 ? FF_DEBUG_PICT_INFO : 0;
        slice_result = kind == 15 ? AVERROR(EIO) : (i % 7 == 2 ? 9 : 0);
        for (unsigned c = 0; c < MAX_COMPONENTS; c++) {
            s.component_id[c] = 11 + c;
            s.quant_index[c] = 3 - c;
            s.h_count[c] = 1 << ((c + i) % 3);
            s.v_count[c] = 1 << ((c + (i / 3)) % 3);
            for (unsigned cls = 0; cls < 3; cls++)
                s.vlcs[cls][c].table = kind == 5 && c == i % 4 ? NULL : &table;
        }
        data[1] = 6 + 2 * count;
        data[2] = count;
        for (unsigned c = 0; c < count; c++) {
            data[at++] = s.component_id[(c + i) % total];
            data[at++] = (((i + c) & 3) << 4) | ((i / 3 + c) & 3);
        }
        data[at++] = i % 64;
        data[at++] = (i / 7) % 64;
        data[at++] = i;
        memcpy(data + at, entropy, sizeof(entropy));
        unsigned size = at + i % (sizeof(entropy) + 1);
        if (kind == 1) data[1] = 1;
        if (kind == 2) data[2] = i & 1 ? 0 : 5;
        if (kind == 3) data[3 + 2 * (count - 1)] = 99;
        if (kind == 4) data[4 + 2 * (count - 1)] = 0xf7;
        if (kind == 6) data[1]--;
        if (kind == 7) size = 2 + i % (at - 2);
        if (kind == 8) data[1] = 2;
        bytestream2_init(&s.gB, data, size);
        init_get_bits8(&s.gb, data, size);
        if (i & 1)
            skip_bits(&s.gb, 7);
        printf("C %u\n", i);
        int status = ff_mjpeg_decode_sos(&s);
        if (status < 0) refused++;
        else accepted++;
        printf("R %d %d %d %d %d %d %d %d %d", status, bytestream2_tell(&s.gB),
               s.nb_components_sos, s.Ss, s.Se, s.Ah, s.Al, s.mb_width, s.mb_height);
        for (unsigned c = 0; c < MAX_COMPONENTS; c++)
            printf(" %d %d %d %d %d %d %d", s.comp_index[c], s.quant_sindex[c], s.nb_blocks[c],
                   s.h_scount[c], s.v_scount[c], s.dc_index[c], s.ac_index[c]);
        printf("\n");
    }
    visible = NULL;
    codec->hwaccel = NULL;
    avcodec_free_context(&codec);
    fprintf(stderr, "%u accepted, %u refused, %d hardware-slice callbacks\n", accepted, refused, slices);
    return !accepted || !refused || !slices;
}
