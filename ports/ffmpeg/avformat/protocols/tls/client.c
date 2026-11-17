/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/tls.h"
#include "libavformat/url.h"
#include "libavutil/bprint.h"
#include "libavutil/log.h"
#include "libavutil/opt.h"

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "material")) {
        AVBPrint output;
        av_bprint_init(&output, 1, (unsigned)strtoul(argv[2], NULL, 10));
        av_bprintf(&output, "prefix:");
        int status = ff_url_read_all(argv[3], &output);
        printf("read %d length %u complete %d text ", status, output.len, av_bprint_is_complete(&output));
        for (char *s = output.str; *s; s++) printf("%02x", (uint8_t)*s);
        puts("");
        av_bprint_finalize(&output, NULL);
        return 0;
    }
    URLContext *parent = NULL;
    AVDictionary *extra = NULL;
    int ret = ffurl_alloc(&parent, argv[2], AVIO_FLAG_READ_WRITE, NULL);
    if (ret < 0) { printf("alloc %d\n", ret); return 0; }
    TLSShared *s = parent->priv_data;
    s->is_dtls = !strcmp(argv[1], "udp");
    for (int i = 3; i < argc; i++) {
        char *eq = strchr(argv[i], '=');
        *eq++ = 0;
        if (!strcmp(argv[i], "whitelist")) av_opt_set(parent, "protocol_whitelist", eq, 0);
        else if (!strcmp(argv[i], "datagram_mtu")) s->mtu = atoi(eq);
        else if (av_opt_set(s, argv[i], eq, 0) < 0) return 2;
    }
    ret = ff_tls_open_underlying(s, parent, argv[2], &extra);
    URLContext *child = s->is_dtls ? s->udp : s->tcp;
    printf("route %d %s host %s verify %s numeric %d listen %d packet %d\n", ret, child ? child->prot->name : "-",
           s->underlying_host, s->host ? s->host : "-", s->numerichost, s->listen, child ? child->max_packet_size : 0);
    if (ret >= 0) {
        uint8_t data[3] = {0};
        if (s->is_dtls && s->listen) {
            int rd = ffurl_read(child, data, sizeof(data));
            printf("in %d %02x%02x%02x\n", rd, data[0], data[1], data[2]);
        } else {
            int wr = ffurl_write(child, (const uint8_t *)"abc", 3);
            int rd = ffurl_read_complete(child, data, sizeof(data));
            printf("io %d %d %02x%02x%02x\n", wr, rd, data[0], data[1], data[2]);
        }
    }
    ffurl_closep(s->is_dtls ? &s->udp : &s->tcp);
    av_dict_free(&extra);
    ffurl_closep(&parent);
    return 0;
}
