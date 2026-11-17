/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavformat/av1.h"
#include "libavformat/avio.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static uint32_t seed = 229067;
static uint32_t word(void)
{
    seed = 1664525*seed+1013904223;
    return seed ^ (seed >> 19);
}

static void closed(AVIOContext *pb, int ret)
{
    uint8_t *out;
    int n = avio_close_dyn_buf(pb, &out);
    printf("bytes %d %d\n",ret,n);
    if (n) fwrite(out,1,n,stdout);
    av_free(out);
}

static int observe(uint8_t *data, int n)
{
    AV1SequenceParameters s;
    memset(&s, 0x55, sizeof(s));
    int ret = ff_av1_parse_seq_header(&s, data, n);
    printf("read %d %d %u %u %u %u %u %u %u %u %u %u %u %u %u\n", n, ret, s.profile,s.level,s.tier,s.bitdepth,
           s.monochrome,s.chroma_subsampling_x,s.chroma_subsampling_y,s.chroma_sample_position,
           s.color_description_present_flag,s.color_primaries,s.transfer_characteristics,s.matrix_coefficients,s.color_range);
    int size = n, offset = -17;
    uint8_t sentinel, *out = &sentinel;
    ret = ff_av1_filter_obus_buf(data, &out, &size, &offset);
    int mode = out == data ? 1 : out == &sentinel ? 0 : 2;
    printf("ownership %d %d %d %d\n", ret, size, offset, mode);
    if (ret >= 0) {
        if (size) fwrite(out+offset, 1, size, stdout);
        if (mode == 2) {
            fwrite(out+size,1,AV_INPUT_BUFFER_PADDING_SIZE,stdout);
            av_free(out);
        }
    }
    printf("count %d\n",ff_av1_filter_obus(NULL, data, n));
    AVIOContext *pb;
    if (avio_open_dyn_buf(&pb) < 0) return 1;
    ret = ff_av1_filter_obus(pb, data, n);
    closed(pb, ret);
    for (int present=0; present<2; ++present) {
        if (avio_open_dyn_buf(&pb) < 0) return 1;
        ret = ff_isom_write_av1c(pb,data,n,present);
        closed(pb,ret);
    }
    return 0;
}

int main(int argc, char **argv)
{
    AVIOContext *pb;
    if (argc != 2 || avio_open_dyn_buf(&pb) < 0) return 1;
    FILE *f = fopen(argv[1],"rb");
    if (!f) return 1;
    fseek(f,0,SEEK_END);
    int size = ftell(f);
    rewind(f);
    uint8_t *raw = av_mallocz(size+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!raw || fread(raw,1,size,f) != (size_t)size) return 1;
    fclose(f);
    av_log_set_level(AV_LOG_QUIET);
    if (observe(raw,size) || ff_isom_write_av1c(pb,raw,size,1)<0) return 1;
    uint8_t *config;
    int n = avio_close_dyn_buf(pb,&config);
    uint8_t *prefix = av_mallocz(n+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!prefix) return 1;
    for (int i=0; i<=n; ++i) {
        if (i) prefix[i-1] = config[i-1];
        if (observe(prefix,i)) return 1;
    }
    av_free(prefix);
    av_free(config);
    static const uint8_t types[] = {1,2,3,4,5,6,7,8,15};
    for (int i=0; i<2048; ++i) {
        uint8_t packet[96+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        int end = 0;
        if (i % 7==0) { packet[end++] = i%2 ? 0x81 : 0x85; end += 3; }
        while (end < 70) {
            unsigned kind = types[word()%FF_ARRAY_ELEMS(types)];
            int ex = word()&1, payload = word()%7;
            packet[end++] = kind<<3 | ex<<2 | 2;
            if (ex) packet[end++] = word();
            packet[end++] = payload;
            for (int j=0; j<payload; ++j) packet[end++] = word();
        }
        int stop = i%3 ? end : (int)(word()%(end+1));
        // GetBitContext requires padding at the supplied logical end.
        memset(packet+stop, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        if (observe(packet,stop)) return 1;
    }
    av_free(raw);
    return ferror(stdout)!=0;
}
