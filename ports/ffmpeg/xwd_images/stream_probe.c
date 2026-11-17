/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"

static int step(AVCodecParserContext *p, AVCodecContext *c, uint8_t *input, int n, int *emitted)
{
    uint8_t *out;
    int size;
    int ret = av_parser_parse2(p, c, &out, &size, input, n, AV_NOPTS_VALUE, AV_NOPTS_VALUE, 0);
    int32_t trace[] = {ret,size,p->pict_type,p->key_frame,p->duration};
    if (fwrite(trace,sizeof(trace),1,stdout) != 1 || (size && fwrite(out,1,size,stdout) != size))
        exit(2);
    *emitted = size;
    return ret;
}

static void run(const uint8_t *data, int length, int limit, int complete)
{
    AVCodecParserContext *p = av_parser_init(AV_CODEC_ID_XWD);
    AVCodecContext *ctx = avcodec_alloc_context3(NULL);
    uint8_t *storage = av_mallocz(limit + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!p || !ctx || !storage) exit(2);
    if (complete) p->flags |= PARSER_FLAG_COMPLETE_FRAMES;
    unsigned round = 0;
    while (length) {
        const int requested = round++ % 3 == 0 ? limit : round % 3 == 1 ? 1 : (limit + 1) / 2;
        int n = length < requested ? length : requested;
        memcpy(storage, data, n);
        memset(storage + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        data += n;
        length -= n;
        uint8_t *src = storage;
        while (n) {
            int emitted, used = step(p, ctx, src, n, &emitted);
            if (used < 0 || used > n || (!used && !emitted)) exit(3);
            src += used;
            n -= used;
        }
    }
    int emitted;
    step(p, ctx, NULL, 0, &emitted);
    av_parser_close(p);
    avcodec_free_context(&ctx);
    av_free(storage);
    const int32_t end[] = {-1,-1,0,0,0};
    if (fwrite(end,sizeof(end),1,stdout) != 1) exit(2);
}

int main(void)
{
    uint32_t req[3];
    while (fread(req,sizeof(req),1,stdin)) {
        uint8_t *input = av_malloc(req[0] + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!input || fread(input,1,req[0],stdin) != req[0]) return 2;
        run(input,req[0],req[1],req[2]);
        av_free(input);
    }
    return ferror(stdin) || ferror(stdout);
}
