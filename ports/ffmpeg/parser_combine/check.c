/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavcodec/avcodec.h"
#include "libavcodec/parser.h"
#include "libavutil/mem.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef WRAP_ALLOCATOR
static int refuse;
void *__real_av_fast_realloc(void *, unsigned *, size_t);
void *__wrap_av_fast_realloc(void *ptr, unsigned *size, size_t need)
{
    if (refuse && need > *size) {
        refuse = 0;
        *size = 0;
        return NULL;
    }
    return __real_av_fast_realloc(ptr, size, need);
}
#endif

static void step(ParseContext *pc, int size, int next, int seed)
{
    uint8_t input[192 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (int i = 0; i < size; i++) input[i] = (29*i + seed) & 255;
    const uint8_t *out = input;
    int n = size;
    int rc = ff_combine_frame(pc, next, &out, &n);
    printf("step %d %d %d %d %d %d %d %d %"PRIx32" %"PRIx64" %d\n", size, next, rc, n,
           pc->index, pc->last_index, pc->overread_index, pc->overread, pc->state, pc->state64,
           out == input);
    if (rc == 0)
        fwrite(out, 1, n + AV_INPUT_BUFFER_PADDING_SIZE, stdout);
    if (rc == -1)
        fwrite(pc->buffer, 1, pc->index + AV_INPUT_BUFFER_PADDING_SIZE, stdout);
}

static void boundaries(void)
{
    ParseContext pc = {0};
    step(&pc, 11, 7, 3);
    step(&pc, 2, 8, 5);
    const int back[] = {0, 1, 7, 8, 9, 63, 64, 65};
    for (unsigned i = 0; i < sizeof(back) / sizeof(*back); i++) {
        step(&pc, 101, END_NOT_FOUND, 13+i);
        step(&pc, 7, END_NOT_FOUND, 27+i);
        step(&pc, 21, -back[i], 33+i);
        step(&pc, 2, 4, 47+i);
        step(&pc, 17, 13, 71+i);
    }
    step(&pc, 37, END_NOT_FOUND, 15);
    step(&pc, 0, END_NOT_FOUND, 0);
    step(&pc, 0, END_NOT_FOUND, 0);
    av_freep(&pc.buffer);
#ifdef WRAP_ALLOCATOR
    pc = (ParseContext){0};
    refuse = 1;
    step(&pc, 64, END_NOT_FOUND, 5);
    step(&pc, 48, END_NOT_FOUND, 6);
    refuse = 1;
    step(&pc, 160, 160, 7);
    step(&pc, 28, END_NOT_FOUND, 8);
    step(&pc, 3, 2, 9);
    av_freep(&pc.buffer);
#endif
}

static void timestamps(void)
{
    /* Overlaps, missing DTS, removal and a negative stream origin. */
    AVCodecParserContext context = {0};
    const int64_t begin[] = {-32, 0, 12, 25};
    const int64_t end[] = {-8, 12, 36, 48};
    for (int i = 0; i < AV_PARSER_PTS_NB; i++) {
        context.cur_frame_offset[i] = begin[i];
        context.cur_frame_end[i] = end[i];
        context.cur_frame_dts[i] = i == 2 ? AV_NOPTS_VALUE : 71 * i;
        context.cur_frame_pts[i] = 83 * i - 100;
        context.cur_frame_pos[i] = 13 + 64 * i;
    }
    for (int fuzzy = 0; fuzzy <= 1; fuzzy++) {
        AVCodecParserContext s = context;
        s.dts = -72;
        s.pts = 86;
        s.pos = 501;
        const int probe[] = {-33, -31, 1, 14, 26, 48};
        for (unsigned i = 0; i < sizeof(probe) / sizeof(*probe); i++) {
            s.cur_offset = probe[i] - 3;
            ff_fetch_timestamp(&s, 3, i == 2 || i == 3, fuzzy);
            printf("stamp %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64,
                   fuzzy, probe[i], s.pts, s.dts, s.pos, s.offset);
            for (int j = 0; j < AV_PARSER_PTS_NB; j++)
                printf(" %"PRId64, s.cur_frame_offset[j]);
            putchar('\n');
            if (i == 2) {
                s.frame_offset = -2;
                s.next_frame_offset = 10;
            }
        }
    }
}

static int parse(const char *codec_name, const char *path, int chunk)
{
    const AVCodec *codec = avcodec_find_decoder_by_name(codec_name);
    AVCodecParserContext *parser = codec ? av_parser_init(codec->id) : NULL;
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    FILE *f = fopen(path, "rb");
    if (!parser || !ctx || !f) return 1;
    uint8_t *input = av_malloc(chunk + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!input) return 2;
    int64_t pos = 0;
    int frames = 0, packet = 0;
    for (;;) {
        int n = fread(input, 1, chunk, f);
        memset(input + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        int used = 0, size;
        do {
            uint8_t *out;
            int64_t pts = packet % 3 ? 203 * (int64_t)packet : AV_NOPTS_VALUE;
            int64_t dts = packet % 5 ? 197 * (int64_t)packet : AV_NOPTS_VALUE;
            int read = av_parser_parse2(parser, ctx, &out, &size, input + used,
                                        n-used, pts, dts, pos);
            if (read < 0 || (!read && !size && n)) return 3;
            if (size) {
                printf("frame %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",
                       frames++, size, parser->frame_offset, parser->next_frame_offset,
                       parser->pts, parser->dts, parser->pos, parser->offset);
                fwrite(out, 1, size, stdout);
            }
            pos += read;
            used += read;
        } while (used < n || (!n && size));
        if (!n) break;
        packet++;
    }
    fclose(f);
    av_free(input);
    av_parser_close(parser);
    avcodec_free_context(&ctx);
    return !frames;
}

int main(int argc, char **argv)
{
    if (argc == 1) { boundaries(); timestamps(); return 0; }
    return argc == 4 ? parse(argv[1], argv[2], atoi(argv[3])) : 4;
}
