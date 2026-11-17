/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Replay every chunk width through libavcodec's public incremental parser. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>

static void observe(AVCodecParserContext *parser, AVCodecContext *codec,
                    const uint8_t *src, int len, int *consumed)
{
    uint8_t *packet;
    int size;
    *consumed = av_parser_parse2(parser, codec, &packet, &size, src, len,
                                 AV_NOPTS_VALUE, AV_NOPTS_VALUE, -1);
    if (*consumed < 0 || *consumed > len || (len && !size && !*consumed))
        exit(2);
    int state[] = {*consumed, size, codec->width, codec->height, codec->coded_width,
                   codec->coded_height, codec->pix_fmt, codec->color_range};
    fwrite(state, sizeof(state), 1, stdout);
    if (size)
        fwrite(packet, 1, size, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    FILE *input = fopen(argv[2], "rb");
    if (!codec || !input)
        return 2;
    fseek(input, 0, SEEK_END);
    int length = ftell(input);
    rewind(input);
    uint8_t *data = malloc(length), *chunk = malloc(length + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data || !chunk || fread(data, 1, length, input) != length)
        return 2;
    fclose(input);
    for (int width = 1; width <= length; width++) {
        AVCodecParserContext *parser = av_parser_init(codec->id);
        AVCodecContext *ctx = avcodec_alloc_context3(codec);
        if (!parser || !ctx)
            return 2;
        for (int off = 0; off < length;) {
            int n = FFMIN(width, length - off);
            memcpy(chunk, data + off, n);
            memset(chunk + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
            off += n;
            for (int i = 0; i < n;) {
                int consumed;
                observe(parser, ctx, chunk + i, n - i, &consumed);
                i += consumed;
            }
        }
        int end;
        observe(parser, ctx, NULL, 0, &end);
        av_parser_close(parser);
        avcodec_free_context(&ctx);
    }
    free(data);
    free(chunk);
    return ferror(stdout) ? 2 : 0;
}
