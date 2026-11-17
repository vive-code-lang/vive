/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/intfloat.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavformat/rtmppkt.h"
#include "libavformat/url.h"

static void hex(const uint8_t *data, size_t count)
{
    for (size_t i = 0; i < count; i++) printf("%02x", data[i]);
}
static unsigned hex_nibble(unsigned char v)
{
    return v < 'a' ? v - '0' : v - 'a' + 10;
}
static size_t unhex(const char *src, uint8_t *dst)
{
    size_t n = strcspn(src, "\r\n") / 2;
    for (size_t i = 0; i < n; ++i)
        dst[i] = (hex_nibble(src[2*i]) << 4) | hex_nibble(src[2*i + 1]);
    return n;
}
static void wire_values(void)
{
    uint8_t buf[100], *p = buf;
    ff_amf_write_bool(&p, -1);
    ff_amf_write_number(&p, av_int2double(UINT64_C(0x7ff800000000fa31)));
    ff_amf_write_string(&p, "media");
    ff_amf_write_string2(&p, "left", NULL);
    ff_amf_write_string2(&p, NULL, "right");
    ff_amf_write_string2(&p, NULL, NULL);
    ff_amf_write_array_start(&p, 4);
    ff_amf_write_object_start(&p);
    ff_amf_write_field_name(&p, "x");
    ff_amf_write_null(&p);
    ff_amf_write_object_end(&p);
    hex(buf, p-buf);
    putchar('\n');
}
static int amf(void)
{
    char *line = NULL;
    size_t capacity = 0;
    uint8_t buf[131072], text[64];
    wire_values();
    while (getline(&line, &capacity, stdin) > 0) {
        size_t n = unhex(line, buf);
        printf("tag %d %d ", ff_amf_tag_size(buf, buf+n), ff_amf_match_string(buf,n,"key"));
        GetByteContext bc;
        double x = av_int2double(UINT64_C(0x1111222233334444));
        bytestream2_init(&bc, buf, n);
        int rc = ff_amf_read_number(&bc,&x);
        printf("n%d/%d/%llx ", rc, bytestream2_tell(&bc), (unsigned long long)av_double2int(x));
        bytestream2_init(&bc, buf, n);
        rc = ff_amf_read_null(&bc);
        printf("z%d/%d ", rc, bytestream2_tell(&bc));
        for (int dest = 0; dest < 18; dest += dest == 0 ? 1 : 7) {
            for (int typed = 0; typed < 2; ++typed) {
                int len = -77;
                memset(text, 0xa5, sizeof(text));
                bytestream2_init(&bc, buf, n);
                rc = typed ? ff_amf_read_string(&bc, text, dest, &len) : ff_amf_get_string(&bc, text, dest, &len);
                printf("s%d/%d/%d/", rc, bytestream2_tell(&bc),len); hex(text, dest+1); putchar(' ');
            }
            memset(text,0xa5,sizeof(text));
            rc = ff_amf_get_field_value(buf,buf+n,(const uint8_t *)"key",text,dest);
            printf("f%d/",rc); hex(text,dest+1); putchar(' ');
        }
        putchar('\n');
    }
    free(line);
    return 0;
}
static int chunks(const char *mode, const char *path, int chunk, int supplied)
{
    RTMPPacket *history = NULL;
    int cap = 0, writing = !strcmp(mode, "write");
    URLContext *h = NULL;
    int status = ffurl_open_whitelist(&h, path, writing ? AVIO_FLAG_WRITE : AVIO_FLAG_READ, NULL, NULL, NULL, NULL, NULL);
    if (status < 0) return 2;
    if (writing) {
        char *line = NULL;
        size_t size = 0;
        while (getline(&line, &size, stdin) > 0) {
            unsigned id, type, stamp, stream;
            int at;
            sscanf(line,"%u %u %u %u %n",&id,&type,&stamp,&stream,&at);
            RTMPPacket p = {0};
            int n = strcspn(line+at,"\n\r")/2;
            if (ff_rtmp_packet_create(&p,id,type,stamp,n)) return 3;
            unhex(line+at,p.data);
            p.extra = stream;
            int written = ff_rtmp_packet_write(h,&p,chunk,&history,&cap);
            printf("write %d %u %d\n",written,p.ts_field,cap);
            ff_rtmp_packet_destroy(&p);
        }
        free(line);
    } else {
        for (;;) {
            RTMPPacket p = {0};
            if (supplied) {
                uint8_t first;
                if (ffurl_read(h,&first,1) != 1) status = AVERROR(EIO);
                else status = ff_rtmp_packet_read_internal(h,&p,chunk,&history,&cap,first);
            } else {
                status = ff_rtmp_packet_read(h,&p,chunk,&history,&cap);
            }
            printf("read %d %d %u %u %u %u %d %d %d ",status,p.channel_id,p.type,p.timestamp,p.ts_field,
                   p.extra,p.size,p.offset,p.read);
            if (p.data) hex(p.data,p.size);
            putchar('\n');
            ff_rtmp_packet_destroy(&p);
            if (status < 0) break;
        }
    }
    for (int i = 0; i < cap; ++i) ff_rtmp_packet_destroy(&history[i]);
    av_free(history);
    ffurl_closep(&h);
    return 0;
}
#ifdef DEBUG
static void trace(void *opaque, int level, const char *format, va_list args)
{
    vprintf(format, args);
}
static void dump_packets(void)
{
    char *line = NULL;
    uint8_t data[8192] = {0};
    size_t cap = 0;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(trace);
    while (getline(&line, &cap, stdin) > 0) {
        char *space = strchr(line, ' ');
        *space = 0;
        RTMPPacket p = { .channel_id = 15, .timestamp = 113, .extra = 41, .data = data };
        p.type = atoi(line);
        p.size = unhex(space + 1, data);
        ff_rtmp_packet_dump(NULL, &p);
    }
    free(line);
}
#endif
int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1],"amf")) return amf();
#ifdef DEBUG
    if (!strcmp(argv[1], "debug")) { dump_packets(); return 0; }
#endif
    return chunks(argv[1],argv[2],atoi(argv[3]),argc > 4 ? atoi(argv[4]) : 0);
}
