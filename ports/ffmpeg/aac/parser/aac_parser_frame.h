/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_PARSER_FRAME_H
#define VIVE_AAC_PARSER_FRAME_H

typedef struct ViveParserFrame {
    AVCodecParserContext *parser;
    AVCodecContext *codec;
    const uint8_t *data;
    int size;
    const uint8_t **output;
    int *output_size;
} ViveParserFrame;

static inline ViveParserFrame vive_parser_frame(AVCodecParserContext *parser, AVCodecContext *codec,
                                                const uint8_t *data, int size,
                                                const uint8_t **output, int *output_size)
{
    *output = NULL;
    *output_size = 0;
    return (ViveParserFrame){ parser, codec, data, size, output, output_size };
}
#endif
