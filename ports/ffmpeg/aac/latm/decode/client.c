/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavcodec/put_bits.h"
#include "libavcodec/aac/aacdec.c"

static int make_frame(uint8_t *wire, int n)
{
    PutBitContext bits;
    int version = n & 1, form = (n / 3) % 8, same = (n / 7) % 5 == 1;
    init_put_bits(&bits, wire, 256);
    put_bits(&bits, 11, n % 61 == 0 ? 0x2b6 : LOAS_SYNC_WORD);
    put_bits(&bits, 13, 0);
    put_bits(&bits, 1, same);
    if (!same) {
        put_bits(&bits, 1, version);
        if (version) {
            put_bits(&bits, 1, n % 13 == 0);
            put_bits(&bits, 10, 0x75);
        }
        put_bits(&bits, 7, 0x40);
        put_bits(&bits, 4, n % 43 == 0);
        put_bits(&bits, 3, n % 47 == 0);
        if (version) {
            int declared = n % 23 == 0 ? 254 : n % 19 == 0 ? 9 : 16;
            put_bits(&bits, 10, declared);
        }
        put_bits(&bits, 16, n % 37 == 0 ? 0xffff : (n & 2) ? 0x1210 : 0x1188);
        put_bits(&bits, 3, form);
        if (!form)
            put_bits(&bits, 8, n % 256);
        else if (form == 1)
            put_bits(&bits, 9, n % 15);
        else if (form >= 3)
            put_bits(&bits, form <= 5 ? 6 : 1, 1);
        put_bits(&bits, 1, n % 5 == 0);
        if (n % 5 == 0) {
            if (version) {
                put_bits(&bits, 10, 13);
            } else {
                if (n & 1) put_bits(&bits, 9, 0x1ca);
                put_bits(&bits, 9, 19);
            }
        }
        put_bits(&bits, 1, n % 7 == 0);
        if (n % 7 == 0) put_bits(&bits, 8, 0xa1);
    }
    if (!form) {
        if (n % 19 == 0) put_bits(&bits, 8, 255);
        put_bits(&bits, 8, n % 11);
    } else if (form & 1 && form != 1) {
        put_bits(&bits, 2, 1);
    }
    int extra = n % 31 == 0 ? 40 : n % 12;
    for (int i = 0; i < extra; i++)
        put_bits(&bits, 8, (i * 7 + n) & 255);
    int size = (put_bits_count(&bits) + 7) / 8;
    flush_put_bits(&bits);
    int payload = (n % 41 == 0 ? size + 12 : size) - 3;
    wire[1] = (wire[1] & 0xe0) | (payload >> 8);
    wire[2] = payload;
    return n % 53 == 0 ? 2 : size;
}

static int read_transport(struct LATMContext *latm, AVPacket *pkt, GetBitContext *bits, int *length)
{
#if CONFIG_LIBVIVE_AAC_CLASSIC
    return latm_decode_transport(latm, pkt, bits, length);
#else
    if (get_bits(bits, 11) != LOAS_SYNC_WORD)
        return AVERROR_INVALIDDATA;
    *length = get_bits(bits, 13) + 3;
    if (*length > pkt->size)
        return AVERROR_INVALIDDATA;
    return read_audio_mux_element(latm, bits);
#endif
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    AVCodecContext *avctx = avcodec_alloc_context3(NULL);
    struct LATMContext *latm = av_mallocz(sizeof(*latm));
    latm->aac_ctx.avctx = avctx;
    int failed = 0, waited = 0, good = 0, refused = 0;
    for (int n = 0; n < 4096; n++) {
        uint8_t wire[256 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        int size = make_frame(wire, n), length = 0;
        AVPacket packet = { .data = wire, .size = size };
        GetBitContext bits;
        av_freep(&avctx->extradata);
        avctx->extradata_size = 0;
        if (n % 3) {
            avctx->extradata_size = (n / 3) % 4;
            avctx->extradata = av_mallocz(avctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
        }
        latm->initialized = (n / 5) & 1;
        latm->audio_mux_version_A = n % 7 == 0;
        latm->frame_length_type = (n / 3) % 8;
        latm->frame_length = n % 15;
        latm->aac_ctx.oc[1].m4ac.sample_rate = n & 1 ? 44100 : 48000;
        latm->aac_ctx.oc[1].m4ac.chan_config = n & 2 ? 2 : 1;
        init_get_bits8(&bits, wire, size);
        if (n % 17 == 0) av_max_alloc(1);
        int ret = read_transport(latm, &packet, &bits, &length);
        av_max_alloc(SIZE_MAX);
        int fields[] = { ret, get_bits_count(&bits), latm->initialized, latm->audio_mux_version_A,
                         latm->frame_length_type, latm->frame_length, avctx->extradata_size,
                         !!avctx->extradata, ret >= 0 ? length : 0 };
        fwrite(fields, sizeof(fields), 1, stdout);
        if (avctx->extradata)
            fwrite(avctx->extradata, avctx->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE, 1, stdout);
        failed += ret < 0; good += !ret; waited += ret > 0; refused += ret == AVERROR(ENOMEM);
    }
    avcodec_free_context(&avctx);
    av_free(latm);
    fprintf(stderr, "%d accepted, %d waiting, %d errors including %d allocation refusals\n",
            good, waited, failed, refused);
    return ferror(stdout) || !good || !waited || !refused;
}
