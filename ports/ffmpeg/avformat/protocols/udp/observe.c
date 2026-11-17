/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive the registered callbacks one at a time to expose datagram boundaries. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/network.h"
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"

static void received(URLContext *h, int size)
{
    uint8_t *data = malloc(size ? size : 1);
    int status = h->prot->url_read(h, data, size);
    printf("read %d", status);
    if (status >= 0) {
        struct sockaddr_storage from;
        socklen_t length;
        char host[128], service[16];
        ff_udp_get_last_recv_addr(h, &from, &length);
        int code = getnameinfo((struct sockaddr *)&from, length, host, sizeof(host), service, sizeof(service),
                               NI_NUMERICHOST | NI_NUMERICSERV);
        printf(" %s %s ", code ? "?" : host, code ? "?" : service);
        for (int i = 0; i < status; ++i) printf("%02x", data[i]);
    }
    putchar('\n');
    free(data);
}

int main(int argc, char **argv)
{
    URLContext *h = NULL;
    AVDictionary *options = NULL;
    int flags = strchr(argv[1], 'r') ? AVIO_FLAG_READ : 0;
    char *line = NULL;
    size_t capacity = 0;
    if (strchr(argv[1], 'w')) flags |= AVIO_FLAG_WRITE;
    if (strchr(argv[1], 'n')) flags |= AVIO_FLAG_NONBLOCK;
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 3; i < argc; ++i) {
        char *sep = strchr(argv[i], '=');
        *sep = 0;
        av_dict_set(&options, argv[i], sep + 1, 0);
    }
    int status = ffurl_open_whitelist(&h, argv[2], flags, NULL, &options, NULL, NULL, NULL);
    av_dict_free(&options);
    if (status < 0) { printf("open %d\n", status); return 0; }
    printf("open 0 %d %d %d %d\n", ff_udp_get_local_port(h), h->max_packet_size, h->is_streamed,
           h->prot->url_get_file_handle(h) >= 0);
    while (getline(&line, &capacity, stdin) >= 0) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0] == 'r') received(h, atoi(line + 1));
        else if (line[0] == 'w') printf("write %d\n", h->prot->url_write(h, (uint8_t *)line + 1, strlen(line + 1)));
        else if (line[0] == 'u') printf("url %d\n", ff_udp_set_remote_url(h, line + 1));
        else if (line[0] == 'a') {
            int port, mode, too_large;
            struct sockaddr_in addr = { .sin_family = AF_INET };
            sscanf(line + 1, "%d %d %d", &port, &mode, &too_large);
            addr.sin_port = htons(port);
            addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
            printf("address %d\n", ff_udp_set_remote_addr(h, (struct sockaddr *)&addr,
                   too_large ? sizeof(struct sockaddr_storage) + 1 : sizeof(addr), mode));
        } else if (line[0] == 's') printf("seek %lld\n", (long long)ffurl_seek(h, 0, SEEK_SET));
        else break;
    }
    free(line);
    printf("close %d\n", ffurl_closep(&h));
    return 0;
}
