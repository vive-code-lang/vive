/* Exercise registered VP5 callbacks and their state between macroblocks. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/vp56.h"

static unsigned trial;
static uint32_t seed = 0x71e5a029;
static uint32_t draw(void)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    return seed ^= seed << 5;
}

static void sample(const char *name, const void *data, size_t length)
{
    printf("%u %s %zu\n", trial, name, length);
    if (fwrite(data, 1, length, stdout) != length) exit(1);
}

static void range_state(const VPXRangeCoder *c, const uint8_t *base)
{
    uint32_t state[] = { c->high, c->bits, c->code_word, c->buffer - base,
                         c->end - base, c->end_reached };
    sample("range", state, sizeof(state));
}

static void headers(VP56Context *s, uint8_t original[2][16])
{
    VP56Macroblock existing = { 0 };
    unsigned good = 0, resized = 0, bad = 0;
    for (trial = 0; trial < 512; trial++) {
        uint8_t packet[16 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        unsigned length = trial & 16 ? draw() % 17 : 16;
        memcpy(packet, original[trial & 1], length);
        if (length && trial & 4) packet[draw() % length] ^= 1u << (draw() % 8);
        if (trial & 8) memset(packet, 0, length / 2);
        s->macroblocks = trial & 2 ? &existing : NULL;
        s->avctx->max_pixels = trial & 64 ? 32 * 32 : INT32_MAX;
        s->frames[VP56_FRAME_CURRENT]->flags |= AV_FRAME_FLAG_DISCARD;
        int rc = s->parse_header(s, packet, length);
        uint32_t state[] = { rc, s->frames[VP56_FRAME_CURRENT]->flags, s->interlaced,
                             s->quantizer, s->dequant_dc, s->dequant_ac, s->avctx->width,
                             s->avctx->height, s->avctx->coded_width, s->avctx->coded_height };
        sample("header", state, sizeof(state));
        range_state(&s->c, packet);
        good += rc == 0;
        resized += rc == VP56_SIZE_CHANGE;
        bad += rc < 0;
    }
    s->macroblocks = NULL;
    fprintf(stderr, "headers=%u changed_size=%u accepted=%u rejected=%u\n", trial, resized, good, bad);
}

static void entropy(VP56Context *s)
{
    VP56RefDc above[8] = { 0 };
    unsigned exhausted = 0, blocks = 0, vectors = 0;
    s->above_blocks = above;
    for (unsigned i = 0; i < sizeof(s->model); i++)
        ((uint8_t *)&s->model)[i] = 1 + draw() % 254;
    for (trial = 0; trial < 256; trial++) {
        uint8_t wire[512 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        size_t length = trial & 4 ? 1 + draw() % 12 : 512;
        for (size_t i = 0; i < length; i++) wire[i] = draw();
        ff_vpx_init_range_decoder(&s->c, wire, length);
        s->frames[VP56_FRAME_CURRENT]->flags = trial & 1 ? AV_FRAME_FLAG_KEY : 0;
        if (!(trial % 13)) {
            s->default_models_init(s);
            sample("defaults", s->modelp, sizeof(s->model));
        }
        s->parse_vector_models(s);
        sample("vector-model", s->modelp, sizeof(s->model));
        range_state(&s->c, wire);
        int rc = s->parse_coeff_models(s);
        sample("coeff-model-result", &rc, sizeof(rc));
        sample("coeff-model", s->modelp, sizeof(s->model));
        range_state(&s->c, wire);
        for (int i = 0; i < 8; i++) {
            VP56mv v;
            s->parse_vector_adjustment(s, &v);
            sample("vector", &v, sizeof(v));
            vectors++;
        }
        range_state(&s->c, wire);
        ff_vp56_init_dequant(s, draw() % 64);
        for (unsigned i = 0; i < sizeof(s->coeff_ctx); i++)
            ((uint8_t *)s->coeff_ctx)[i] = draw() % 6;
        for (int i = 0; i < 4; i++) s->coeff_ctx_last[i] = draw() % 65;
        for (int i = 0; i < 8; i++) above[i].not_null_dc = draw() % 6;
        for (int i = 0; i < 6; i++) s->above_block_idx[i] = draw() % 8;
        for (int step = 0; step < 15; step++) {
            memset(s->idct_selector, 0x57, sizeof(s->idct_selector));
            memset(s->block_coeff, 0x73, sizeof(s->block_coeff));
            rc = s->parse_coeff(s);
            sample("coeff-result", &rc, sizeof(rc));
            range_state(&s->c, wire);
            sample("coeff", s->block_coeff, sizeof(s->block_coeff));
            sample("selector", s->idct_selector, sizeof(s->idct_selector));
            sample("history", s->coeff_ctx, sizeof(s->coeff_ctx));
            sample("last", s->coeff_ctx_last, sizeof(s->coeff_ctx_last));
            sample("above", above, sizeof(above));
            if (rc < 0) { exhausted++; break; }
            blocks += 6;
        }
    }
    s->above_blocks = NULL;
    fprintf(stderr, "models=%u vectors=%u blocks=%u exhausted=%u\n", trial, vectors, blocks, exhausted);
}

static void edges(VP56Context *s)
{
    for (trial = 0; trial < 1024; trial++) {
        uint8_t plane[31 * 19];
        int pitch = 16 + draw() % 16;
        int stride = trial & 1 ? -pitch : pitch;
        int x = 2 + draw() % (pitch - 13);
        int y = stride < 0 ? 15 : 3;
        for (unsigned i = 0; i < sizeof(plane); i++)
            plane[i] = trial & 4 ? draw() : ((draw() & 1) ? 255 : 0);
        int threshold = (trial >> 3) % 65;
        (trial & 2 ? s->vp5dsp.edge_filter_ver : s->vp5dsp.edge_filter_hor)
            (plane + y * pitch + x, stride, threshold);
        sample("edge", plane, sizeof(plane));
    }
    fprintf(stderr, "edges=%u\n", trial);
}

int main(int argc, char **argv)
{
    uint8_t original[2][16];
    if (argc != 2) return 2;
    FILE *input = fopen(argv[1], "rb");
    if (!input || fread(original, 1, sizeof(original), input) != sizeof(original)) return 2;
    fclose(input);
    av_log_set_level(AV_LOG_QUIET);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_VP5);
    AVCodecContext *av = avcodec_alloc_context3(codec);
    if (!codec || !av) return 2;
    av->thread_count = 1;
    av->error_concealment = 0;
    if (avcodec_open2(av, codec, NULL) < 0) return 2;
    VP56Context *s = av->priv_data;
    headers(s, original);
    entropy(s);
    edges(s);
    avcodec_free_context(&av);
    return fflush(stdout) != 0;
}
