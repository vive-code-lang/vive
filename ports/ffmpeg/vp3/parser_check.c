/* Exercise every packet header and zero-copy output through the public parser dispatcher. */
#include <stdio.h>
#include "libavcodec/avcodec.h"

int main(void)
{
    const enum AVCodecID codecs[] = { AV_CODEC_ID_THEORA, AV_CODEC_ID_VP3, AV_CODEC_ID_VP6,
                                      AV_CODEC_ID_VP6F, AV_CODEC_ID_VP6A };
    for (unsigned i = 0; i < sizeof(codecs)/sizeof(codecs[0]); i++) {
        AVCodecContext *av = avcodec_alloc_context3(NULL);
        AVCodecParserContext *parser = av_parser_init(codecs[i]);
        if (!parser || !av) return 2;
        av->codec_id = codecs[i];
        av->codec_type = AVMEDIA_TYPE_VIDEO;
        uint8_t packet[7 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 }, *out;
        int size;
        for (unsigned value = 0; value < 256; value++) {
            packet[0] = value;
            int n = 1 + value % 7;
            int rc = av_parser_parse2(parser, av, &out, &size, packet, n, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
            int predicted = value & (codecs[i] == AV_CODEC_ID_THEORA ? 0x40 : 0x80);
            if (rc != n || size != n || out != packet ||
                parser->pict_type != (predicted ? AV_PICTURE_TYPE_P : AV_PICTURE_TYPE_I)) return 1;
        }
        if (av_parser_parse2(parser, av, &out, &size, NULL, 0, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0) ||
            size || parser->pict_type != AV_PICTURE_TYPE_I) return 1;
        av_parser_close(parser);
        avcodec_free_context(&av);
    }
    puts("1280 public packet headers and five flushes matched");
    return 0;
}
