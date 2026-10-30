/* Feed a registered parser the same packet fragments a demuxer supplies. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

static int parse(AVCodecParserContext *parser, AVCodecContext *codec, const uint8_t *data,
                 int size, int pos)
{
    uint8_t *out;
    int length;
    int used = av_parser_parse2(parser, codec, &out, &length, data, size,
                                pos, pos, pos);
    printf("%d %d %d %d %d %" PRId64 " %d %d %" PRId64 " %" PRId64 " ",
           pos, size, used, length, parser->duration, codec->bit_rate,
           codec->ch_layout.order, codec->ch_layout.nb_channels,
           parser->frame_offset, parser->next_frame_offset);
    for (int i = 0; i < length; i++)
        printf("%02x", out[i]);
    putchar('\n');
    return used;
}

int main(int argc, char **argv)
{
    if (argc != 6)
        return 2;
    enum AVCodecID id = strcmp(argv[1], "nb") ? AV_CODEC_ID_AMR_WB : AV_CODEC_ID_AMR_NB;
    char *separator;
    int channels = strtol(argv[2], &separator, 10);
    int later_channels = *separator == '/' ? atoi(separator + 1) : -1;
    int chunk = atoi(argv[3]);
    int complete = atoi(argv[4]);
    FILE *file = fopen(argv[5], "rb");
    if (!file || chunk <= 0)
        return 2;
    AVCodecParserContext *parser = av_parser_init(id);
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    if (!parser || !codec)
        return 3;
    codec->codec_id = id;
    codec->bit_rate = 98765;
    if (channels)
        av_channel_layout_default(&codec->ch_layout, channels);
    if (complete)
        parser->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    uint8_t *buffer = av_malloc(chunk + AV_INPUT_BUFFER_PADDING_SIZE);
    int pos = 0;
    int n;
    while ((n = fread(buffer, 1, chunk, file)) > 0) {
        if (later_channels >= 0 && pos >= 40) {
            av_channel_layout_uninit(&codec->ch_layout);
            av_channel_layout_default(&codec->ch_layout, later_channels);
            later_channels = -1;
        }
        memset(buffer + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        int at = 0;
        int calls = 0;
        while (at < n) {
            int used = parse(parser, codec, buffer + at, n - at, pos + at);
            if (used < 0 || used > n - at || ++calls > 2 * n + 2)
                return 4;
            at += used;
        }
        pos += n;
    }
    parse(parser, codec, NULL, 0, pos);
    parse(parser, codec, NULL, 0, pos);
    av_free(buffer);
    av_parser_close(parser);
    avcodec_free_context(&codec);
    fclose(file);
    return 0;
}
