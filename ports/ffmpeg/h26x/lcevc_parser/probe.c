/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../tests/parser_io.h"
#ifndef VIVE_LCEVC_PUBLIC_ONLY
#include "libavcodec/lcevc_parser.c"
#endif

#ifndef VIVE_LCEVC_PUBLIC_ONLY
static int metadata(void)
{
    uint8_t *data;
    int size;
    while ((size = record(&data)) >= AV_INPUT_BUFFER_PADDING_SIZE) {
        H2645NAL nal = { .data = data, .size = size - AV_INPUT_BUFFER_PADDING_SIZE };
        AVCodecParserContext parser = { .width = 1, .height = 2, .format = AV_PIX_FMT_NONE };
        AVCodecContext codec = { .profile = -99, .level = -99 };
        int status = parse_nal_unit(&parser, &codec, &nal);
        printf("%d %d %d %d %d %d\n", status, parser.width, parser.height, parser.format,
               codec.profile, codec.level);
        av_free(data);
    }
    return size != -1;
}
#endif

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc != 2)
        return 1;
#ifndef VIVE_LCEVC_PUBLIC_ONLY
    if (!strcmp(argv[1], "metadata"))
        return metadata();
#endif
    return public_parser(AV_CODEC_ID_LCEVC, !strcmp(argv[1], "complete"));
}
