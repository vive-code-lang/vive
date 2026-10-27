/* Compare original registered JPEG reader state, published VLCs, and diagnostic order. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/mjpegdec.h"
#include "libavcodec/vlc.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static MJpegDecodeContext *decoder;
static const uint8_t *start;
static unsigned step;

static void record_log(void *context, int level, const char *fmt, va_list ap)
{
    char message[256];
    vsnprintf(message, sizeof(message), fmt, ap);
    if (context == decoder->avctx)
        printf("L %u %d %td %s", step, level, decoder->gB.buffer - start, message);
}

static void hex(const uint8_t *p, size_t size)
{
    for (size_t i = 0; i < size; i++)
        printf("%02x", p[i]);
}

static void clear_tables(void)
{
    for (int k = 0; k < 3; k++)
        for (int i = 0; i < 4; i++)
            ff_vlc_free(&decoder->vlcs[k][i]);
    memset(decoder->vlcs, 0, sizeof(decoder->vlcs));
    memset(decoder->quant_matrixes, 0x5a, sizeof(decoder->quant_matrixes));
    memset(decoder->raw_huffman_lengths, 0, sizeof(decoder->raw_huffman_lengths));
    memset(decoder->raw_huffman_values, 0x53, sizeof(decoder->raw_huffman_values));
    for (int i = 0; i < 4; i++)
        decoder->qscale[i] = 81;
}

static void snapshot(FILE *raw, int kind, int rc)
{
    printf("R %u %d %d %td", step, kind, rc, decoder->gB.buffer - start);
    for (int i = 0; i < 4; i++)
        printf(" %d", decoder->qscale[i]);
    for (int t = 0; t < 4; t++) {
        putchar(' ');
        for (int i = 0; i < 64; i++)
            printf("%04x", decoder->quant_matrixes[t][i]);
    }
    for (int k = 0; k < 2; k++) {
        for (int t = 0; t < 4; t++) {
            const uint8_t *lengths = decoder->raw_huffman_lengths[k][t];
            int used = 0;
            for (int i = 0; i < 16; i++)
                used += lengths[i];
            putchar(' ');
            hex(lengths,16);
            hex(decoder->raw_huffman_values[k][t],used);
        }
    }
    for (int k = 0; k < 3; k++)
        for (int t = 0; t < 4; t++) {
            const VLC *vlc = &decoder->vlcs[k][t];
            printf(" %d,%d,%d", vlc->bits, vlc->table_size, !!vlc->table);
            for (int i = 0; vlc->table && i < vlc->table_size; i++)
                printf(",%04x%04x", (uint16_t)vlc->table[i].sym, (uint16_t)vlc->table[i].len);
        }
    putchar('\n');
    fwrite(decoder->raw_huffman_values, 1, sizeof(decoder->raw_huffman_values), raw);
}

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    FILE *input = fopen(argv[1], "rb"), *raw = fopen(argv[2], "wb");
    decoder = av_mallocz(sizeof(*decoder));
    decoder->avctx = avcodec_alloc_context3(NULL);
    av_log_set_callback(record_log);
    av_log_set_level(AV_LOG_DEBUG);
    clear_tables();
    uint8_t h[6];
    while (fread(h, 1, sizeof(h), input) == sizeof(h)) {
        if (!h[0]) {
            clear_tables();
            continue;
        }
        unsigned size = AV_RL32(h + 2);
        uint8_t *buf = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (fread(buf, 1, size, input) != size)
            return 1;
        start = buf;
        bytestream2_init(&decoder->gB, buf, size);
        decoder->avctx->err_recognition = h[1] ? AV_EF_EXPLODE : 0;
        int rc = h[0] == 1 ? ff_mjpeg_decode_dqt(decoder) : ff_mjpeg_decode_dht(decoder);
        snapshot(raw, h[0], rc);
        av_free(buf);
        step++;
    }
    clear_tables();
    avcodec_free_context(&decoder->avctx);
    av_free(decoder);
    fclose(raw);
    fclose(input);
    return 0;
}
