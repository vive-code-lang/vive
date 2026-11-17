/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/h2645_sei.h"
#include "libavutil/film_grain_params.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

/* Losslessly omit runs of zeroes from fixed-layout state and side data. */
static void dump(const void *data, size_t length)
{
    const uint8_t *bytes = data;
    printf("%zu:", length);
    for (size_t i = 0; i < length; ) {
        while (i < length && !bytes[i]) i++;
        if (i == length) break;
        printf("%zu=", i);
        while (i < length && bytes[i]) printf("%02x", bytes[i++]);
        putchar(',');
    }
    putchar(' ');
}

static void buffer(const AVBufferRef *ref)
{
    if (!ref) {
        fputs("- ", stdout);
        return;
    }
    printf("%d/", av_buffer_get_ref_count(ref));
    dump(ref->data, ref->size);
}

static void snapshot(const H2645SEI *s)
{
    H2645SEI flat = *s;
    flat.a53_caption.buf_ref = NULL;
    flat.unregistered.buf_ref = NULL;
    flat.lcevc.info = flat.dynamic_hdr_plus.info = flat.dynamic_hdr_vivid.info = NULL;
    flat.film_grain_characteristics = NULL;
    memset(flat.aom_film_grain.sets, 0, sizeof(flat.aom_film_grain.sets));
    dump(&flat, sizeof(flat));
    buffer(s->a53_caption.buf_ref);
    buffer(s->lcevc.info);
    buffer(s->dynamic_hdr_plus.info);
    buffer(s->dynamic_hdr_vivid.info);
    for (int i = 0; i < 8; i++) buffer(s->aom_film_grain.sets[i]);
    printf("users:%d ", !!s->unregistered.buf_ref);
    for (unsigned i = 0; i < s->unregistered.nb_buf_ref; i++) buffer(s->unregistered.buf_ref[i]);
    if (s->film_grain_characteristics)
        dump(s->film_grain_characteristics, sizeof(*s->film_grain_characteristics));
    else
        fputs("- ", stdout);
}

static void side_data(AVFrameSideData **sd, int n)
{
    printf("side:%d ", n);
    for (int i = 0; i < n; i++) {
        printf("%d ", sd[i]->type);
        dump(sd[i]->data, sd[i]->size);
    }
}

typedef struct Run {
    H2645SEI sei[2];
    AVCodecContext *avctx;
    AVFrame *frame;
} Run;

static void clear(Run *r)
{
    ff_h2645_sei_reset(&r->sei[0]);
    ff_h2645_sei_reset(&r->sei[1]);
    memset(r->sei, 0, sizeof(r->sei));
    av_frame_free(&r->frame);
    avcodec_free_context(&r->avctx);
}

static int start(Run *r, int strict, int prefer)
{
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_H264);
    clear(r);
    r->avctx = avcodec_alloc_context3(decoder);
    r->frame = av_frame_alloc();
    if (!decoder || !r->avctx || !r->frame) return -1;
    r->frame->width = 640;
    r->frame->height = 368;
    r->avctx->thread_count = 1;
    r->avctx->strict_std_compliance = strict ? FF_COMPLIANCE_STRICT : FF_COMPLIANCE_NORMAL;
    if (prefer) {
        r->avctx->side_data_prefer_packet = av_malloc(sizeof(int));
        if (!r->avctx->side_data_prefer_packet) return -1;
        r->avctx->side_data_prefer_packet[0] = -1;
        r->avctx->nb_side_data_prefer_packet = 1;
    }
    return avcodec_open2(r->avctx, decoder, NULL);
}

int main(void)
{
    Run r = {0};
    uint8_t header[12];
    H2645VUI vui = { .video_signal_type_present_flag = 1, .video_full_range_flag = 1,
                     .colour_description_present_flag = 1, .colour_primaries = 9,
                     .transfer_characteristics = 16, .matrix_coeffs = 9 };
    const enum AVCodecID codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC };
    av_log_set_level(AV_LOG_QUIET);
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned flags = header[1], size = AV_RB32(header + 8);
        int limit = (int32_t)AV_RB32(header + 4);
        enum AVCodecID codec = codecs[flags & 3];
        H2645SEI *state = &r.sei[!!(flags & 16)];
        if ((flags & 128) && start(&r, flags & 4, flags & 8) < 0) return 2;
        uint8_t *payload = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!payload || fread(payload, 1, size, stdin) != size) return 2;
        GetBitContext bits;
        GetByteContext bytes;
        init_get_bits8(&bits, payload, size);
        bytestream2_init(&bytes, payload, size);
        skip_bits_long(&bits, header[3] * 8);
        bytestream2_skip(&bytes, header[3]);
        if (limit >= 0) av_max_alloc(limit);
        int ret = 0;
        switch (header[0]) {
        case 'D':
            ret = ff_h2645_sei_message_decode(state, header[2], codec, &bits, &bytes, NULL);
            break;
        case 'C': ret = ff_h2645_sei_ctx_replace(&r.sei[1], &r.sei[0]); break;
        case 'R': ff_h2645_sei_reset(state); break;
        case 'A': ret = ff_h2645_sei_to_context(r.avctx, state); break;
        case 'F':
            ret = ff_h2645_sei_to_frame(r.frame, state, codec, r.avctx,
                                        flags & 32 ? NULL : &vui, 10, 12, 0x5678);
            break;
        default: return 2;
        }
        av_max_alloc(SIZE_MAX);
        printf("%c %d %d %d ", header[0], ret, get_bits_count(&bits), bytestream2_tell(&bytes));
        snapshot(&r.sei[0]);
        snapshot(&r.sei[1]);
        printf("trc:%d ", r.frame->color_trc);
#if FF_API_CODEC_PROPS
        printf("properties:%u ", r.avctx->properties);
#endif
        side_data(r.frame->side_data, r.frame->nb_side_data);
        side_data(r.avctx->decoded_side_data, r.avctx->nb_decoded_side_data);
        putchar('\n');
        av_free(payload);
    }
    clear(&r);
    return ferror(stdin) || ferror(stdout);
}
