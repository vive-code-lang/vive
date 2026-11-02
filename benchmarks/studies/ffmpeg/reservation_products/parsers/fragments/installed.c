#include <libavcodec/avcodec.h>
#include <libavcodec/codec_desc.h>
#include <libavutil/mem.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    const AVCodecDescriptor *codec = avcodec_descriptor_get_by_name(argv[1]);
    if (!codec)
        return 3;
    AVCodecParserContext *parser = av_parser_init(codec->id);
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    FILE *file = fopen(argv[2], "rb"), *output = fopen(argv[3], "wb");
    uint8_t data[29 + AV_INPUT_BUFFER_PADDING_SIZE], *frame;
    int size, frames = 0, total = 0;
    if (!parser || !ctx || !file || !output)
        return 4;
    ctx->codec_id = codec->id;
    ctx->codec_type = codec->type;
    size_t n;
    while ((n = fread(data, 1, 29, file))) {
        int at = 0;
        memset(data + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        while (at < n) {
            int consumed = av_parser_parse2(parser, ctx, &frame, &size, data + at, n - at,
                                            AV_NOPTS_VALUE, AV_NOPTS_VALUE, -1);
            if (consumed < 0 || (!consumed && !size))
                return 5;
            at += consumed;
            if (size) {
                fwrite(frame, 1, size, output);
                frames++;
                total += size;
            }
        }
    }
    do {
        av_parser_parse2(parser, ctx, &frame, &size, NULL, 0, AV_NOPTS_VALUE, AV_NOPTS_VALUE, -1);
        if (size) {
            fwrite(frame, 1, size, output);
            frames++;
            total += size;
        }
    } while (size);
    fclose(file);
    fclose(output);
    av_parser_close(parser);
    avcodec_free_context(&ctx);
    printf("%d %d\n", frames, total);
    return 0;
}
