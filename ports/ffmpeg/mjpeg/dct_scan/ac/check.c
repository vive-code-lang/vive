/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the original scan functions beside the Surface driver, with the same
 * coefficient readers and instrumented IDCT dispatch in both. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/mjpegdec.c"
#define mjpeg_decode_scan_progressive_ac checked_ac_scan
#define mjpeg_idct_scan_progressive_ac checked_render
#include "ac_adapter.h"
#undef mjpeg_decode_scan_progressive_ac
#undef mjpeg_idct_scan_progressive_ac

static unsigned seed = 0x1d17ac;
static unsigned sample(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

static char message[256];
static void record(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        size_t used = strlen(message);
        vsnprintf(message + used, sizeof(message) - used, format, args);
    }
}

static int scans(MJpegDecodeContext *ref, MJpegDecodeContext *got)
{
    int rc_ok = 0, errors = 0;
    int16_t a[40][64], b[40][64];
    uint8_t last_a[40], last_b[40], buffer[512 + AV_INPUT_BUFFER_PADDING_SIZE];
    for (int trial = 0; trial < 12000; trial++) {
        int c = trial & 3, length = sample() % 180;
        ref->comp_index[0] = got->comp_index[0] = c;
        ref->restart_interval = got->restart_interval = sample() % 5;
        ref->restart_count = got->restart_count = 19;
        ref->Ss = got->Ss = 1 + sample() % 63;
        ref->Se = got->Se = (trial % 13) ? ref->Ss + sample() % (64 - ref->Ss) : sample() % 69;
        ref->Ah = got->Ah = (trial >> 2) & 1;
        ref->Al = got->Al = sample() % 14;
        ref->mb_width = got->mb_width = sample() % 6;
        ref->mb_height = got->mb_height = sample() % 5;
        ref->block_stride[c] = got->block_stride[c] = ref->mb_width + sample() % 4;
        ref->blocks[c] = a; got->blocks[c] = b;
        ref->last_nnz[c] = last_a; got->last_nnz[c] = last_b;
        ref->coefs_finished[c] = got->coefs_finished[c] = (uint64_t)sample() << 32 | sample();
        ref->ac_index[0] = got->ac_index[0] = sample() & 1;
        ref->quant_sindex[0] = got->quant_sindex[0] = 0;
        ref->avctx->codec_id = trial % 7 ? AV_CODEC_ID_MJPEG : AV_CODEC_ID_MJPEGB;
        for (int i = 0; i < 64; i++) {
            ref->quant_matrixes[0][i] = got->quant_matrixes[0][i] = sample() & 255;
            ref->permutated_scantable[i] = got->permutated_scantable[i] = (13 * i) & 63;
        }
        for (int j = 0; j < 40; j++) {
            last_a[j] = sample() & 63;
            for (int i = 0; i < 64; i++) a[j][i] = (sample() & 7) ? 0 : sample();
        }
        memcpy(b, a, sizeof(a)); memcpy(last_b, last_a, sizeof(last_a));
        memset(buffer, 0, sizeof(buffer));
        for (int i = 0; i < length; i++) buffer[i] = trial % 4 ? sample() : 0x0a;
        if (length > 8 && trial % 2) {
            buffer[length / 2] = 255;
            buffer[length / 2 + 1] = 0xd0 + (trial & 7);
        }
        bytestream2_init(&ref->gB, buffer, length);
        got->gB = ref->gB;
        init_get_bits8(&ref->gb, buffer, length);
        got->gb = ref->gb;
        message[0] = 0;
        int x = mjpeg_decode_scan_progressive_ac(ref);
        char expected[sizeof(message)]; strcpy(expected, message);
        message[0] = 0;
        int y = checked_ac_scan(got);
        if (x != y || ref->restart_count != got->restart_count ||
            ref->coefs_finished[c] != got->coefs_finished[c] || strcmp(expected, message) ||
            bytestream2_tell(&ref->gB) != bytestream2_tell(&got->gB) ||
            get_bits_count(&ref->gb) != get_bits_count(&got->gb) ||
            memcmp(a, b, sizeof(a)) || memcmp(last_a, last_b, sizeof(last_a))) {
            fprintf(stderr, "scan %d, component %d, band %d:%d, status %d/%d\n",
                    trial, c, ref->Ss, ref->Se, x, y);
            return 1;
        }
        if (x < 0) errors++; else rc_ok++;
    }
    printf("scans %d accepted %d refused\n", rc_ok, errors);
    return 0;
}

enum { PLANES = 4, BLOCKS = 256, PLANE_BYTES = 160 * 1024 };
typedef struct Tile { int c, block; ptrdiff_t offset, stride; } Tile;
static Tile trace[PLANES * BLOCKS];
static int used;
static AVFrame *frame;
static void render_tile(uint8_t *dst, ptrdiff_t stride, int16_t *coeff)
{
    int c = coeff[0];
    trace[used++] = (Tile){ c, coeff[1], dst - frame->data[c], stride };
    dst[0] ^= (uint8_t)(coeff[1] + c + 1);
}

static int renders(MJpegDecodeContext *ref, MJpegDecodeContext *got)
{
    AVFrame *a = av_frame_alloc(), *b = av_frame_alloc();
    uint8_t (*pa)[PLANE_BYTES] = av_malloc(PLANES * PLANE_BYTES);
    uint8_t (*pb)[PLANE_BYTES] = av_malloc(PLANES * PLANE_BYTES);
    int16_t (*blocks)[BLOCKS][64] = av_mallocz(PLANES * sizeof(*blocks));
    Tile saved[PLANES * BLOCKS];
    int calls = 0;
    ref->picture_ptr = a; got->picture_ptr = b;
    ref->idsp.idct_put = got->idsp.idct_put = render_tile;
    for (int c = 0; c < PLANES; c++) {
        ref->blocks[c] = got->blocks[c] = blocks[c];
        for (int i = 0; i < BLOCKS; i++) { blocks[c][i][0] = c; blocks[c][i][1] = i; }
        a->data[c] = pa[c] + PLANE_BYTES / 2;
        b->data[c] = pb[c] + PLANE_BYTES / 2;
    }
    for (int t = 0; t < 768; t++) {
        ref->nb_components = got->nb_components = 1 + (t & 3);
        ref->width = got->width = 1 + sample() % 15;
        ref->height = got->height = 1 + sample() % 10;
        ref->h_max = got->h_max = 1 + sample() % 3;
        ref->v_max = got->v_max = 1 + sample() % 2;
        ref->bits = got->bits = (int[]){ 7,8,12,16 }[(t >> 2) & 3];
        ref->lossless = got->lossless = (t >> 4) & 1;
        ref->interlaced = got->interlaced = (t >> 5) & 1;
        ref->bottom_field = got->bottom_field = (t >> 6) & 1;
        ref->avctx->lowres = (t >> 7) & 3;
        for (int c = 0; c < PLANES; c++) {
            ref->h_count[c] = got->h_count[c] = 1 + sample() % ref->h_max;
            ref->v_count[c] = got->v_count[c] = 1 + sample() % ref->v_max;
            ref->linesize[c] = got->linesize[c] = (t % 3 ? 1 : -1) * (256 + 16 * c);
            ref->block_stride[c] = got->block_stride[c] = ref->width + sample() % 4;
            ref->coefs_finished[c] = got->coefs_finished[c] = (sample() & 1) ? UINT64_MAX : 7;
        }
        memset(pa, 0x53, PLANES * PLANE_BYTES); memcpy(pb, pa, PLANES * PLANE_BYTES);
        frame = a; used = 0; message[0] = 0;
        mjpeg_idct_scan_progressive_ac(ref);
        int before = used; memcpy(saved, trace, before * sizeof(Tile));
        char expected[sizeof(message)]; strcpy(expected, message);
        frame = b; used = 0; message[0] = 0;
        checked_render(got);
        if (used != before || memcmp(trace, saved, used * sizeof(Tile)) ||
            memcmp(pa, pb, PLANES * PLANE_BYTES) || strcmp(expected,message)) {
            fprintf(stderr, "reconstruction %d, lowres %d, calls %d/%d\n", t, ref->avctx->lowres, before, used);
            return 1;
        }
        calls += used;
    }
    printf("768 reconstructions, %d IDCT dispatches\n", calls);
    av_free(blocks); av_free(pa); av_free(pb); av_frame_free(&a); av_frame_free(&b);
    return 0;
}

int main(void)
{
    MJpegDecodeContext *ref = av_mallocz(sizeof(*ref)), *got = av_malloc(sizeof(*got));
    ref->avctx = avcodec_alloc_context3(NULL);
    av_log_set_callback(record);
    if (init_default_huffman_tables(ref) < 0) return 1;
    *got = *ref;
    int status = scans(ref, got) || renders(ref, got);
    for (int t = 0; t < 3; t++) for (int i = 0; i < 2; i++) ff_vlc_free(&ref->vlcs[t][i]);
    av_free(ref->buffer); av_free(got->buffer);
    avcodec_free_context(&ref->avctx);
    av_free(ref); av_free(got);
    return status;
}
