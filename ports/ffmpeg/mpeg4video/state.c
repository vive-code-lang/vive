/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavcodec/mpeg4video.h"
#include "libavcodec/mpegutils.h"
#include "libavutil/mem.h"
#include <stdio.h>
static void record(int n, const void *data, size_t bytes)
{
    fwrite(&n, sizeof(n), 1, stdout);
    fwrite(data, 1, bytes, stdout);
}
static void test_motion(void)
{
    MpegEncContext s = {0};
    AVCodecContext av = {0};
    uint32_t types[1];
    int8_t ref[4] = {0, 0, 1, 1};
    int16_t motion[4][2] = {{-128, 127}, {-32, 31}, {1, -1}, {0, 0}};
    int16_t fields[2][1][2] = {{{-187, 17}}, {{9, -29}}};
    int modes[] = { MB_TYPE_16x16, MB_TYPE_16x8 | MB_TYPE_INTERLACED, MB_TYPE_8x8 };
    s.avctx = &av; s.next_pic.mb_type = types; s.next_pic.ref_index[0] = ref;
    s.next_pic.motion_val[0] = motion;
    for (int i = 0; i < 4; i++) s.block_index[i] = i;
    for (int i = 0; i < 2; i++) s.p_field_mv_table[i][0] = fields[i];
    for (int type = 0; type < FF_ARRAY_ELEMS(modes); type++)
        for (int top = 0; top < 2; top++)
        for (int q = 0; q < 2; q++)
        for (int bugs = 0; bugs < 2; bugs++)
        for (int period = 2; period <= 16; period += 2)
        for (int dist = 1; dist <= period; dist++)
        for (int delta = -2; delta <= 2; delta++) {
            types[0] = modes[type];
            s.top_field_first = top; s.quarter_sample = q;
            s.pp_time = period; s.pb_time = dist;
            s.pp_field_time = 2 * period; s.pb_field_time = 2 * dist;
            av.workaround_bugs = bugs ? FF_BUG_DIRECT_BLOCKSIZE : 0;
            ff_mpeg4_init_direct_mv(&s);
            memset(s.mv, 0x75, sizeof(s.mv)); memset(s.field_select, 0x15, sizeof(s.field_select));
            int flags = ff_mpeg4_set_direct_mv(&s, delta, 1 - delta);
            record(flags, s.mv, sizeof(s.mv)); record(s.mv_type, s.field_select, sizeof(s.field_select));
        }
    int16_t ac[480][16];
    s.mb_height = 4; s.b8_stride = 11; s.mb_stride = 6; s.ac_val = ac + 12;
    for (int y = 0; y < 4; y++)
        for (int x = 0; x < 5; x++) {
            s.mb_x = x; s.mb_y = y;
            memset(ac, 0x55, sizeof(ac)); memset(s.last_mv, 0x77, sizeof(s.last_mv));
            ff_mpeg4_clean_buffers(&s); record(x, ac, sizeof(ac)); record(y, s.last_mv, sizeof(s.last_mv));
        }
}
static int test_parser(const char *name)
{
    FILE *f = fopen(name, "rb");
    if (!f || fseek(f, 0, SEEK_END)) return 1;
    long len = ftell(f);
    rewind(f);
    uint8_t *data = av_mallocz(len + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!data || fread(data, 1, len, f) != len) return 2;
    fclose(f);
    int steps[] = {1, 3, 4093, 65536};
    for (int j = 0; j < FF_ARRAY_ELEMS(steps); j++) {
        AVCodecParserContext *parser = av_parser_init(AV_CODEC_ID_MPEG4);
        AVCodecContext *av = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_MPEG4));
        if (!parser || !av) return 3;
        int offset = 0;
        for (;;) {
            uint8_t *out;
            int count;
            int used = av_parser_parse2(parser, av, &out, &count, data + offset,
                FFMIN(steps[j], len - offset), AV_NOPTS_VALUE, AV_NOPTS_VALUE, offset);
            if (used < 0 || (!used && !count && offset < len)) return 4;
            if (count) {
                int facts[] = { parser->pict_type, av->width, av->height, av->has_b_frames };
                record(count, facts, sizeof(facts)); fwrite(out, 1, count, stdout);
            }
            if (offset == len) break;
            offset += used;
        }
        av_parser_close(parser); avcodec_free_context(&av);
    }
    av_free(data);
    return 0;
}
int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    test_motion();
    return test_parser(argv[1]) || ferror(stdout);
}
