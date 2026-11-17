/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/tls.h"
#include "libavformat/url.h"
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/opt.h"

int main(int argc, char **argv)
{
    int server = !strcmp(argv[1], "server"), port = atoi(argv[3]);
    int datagram = strcmp(argv[2], "tls") != 0, external = !strcmp(argv[2], "external");
    char uri[200], transport[240];
    uint8_t request[68] = "probe:", local[60] = {0}, answer[2] = {0x35,0}, large[3200] = {0};
    int status = 0, empty = 0, extra = 0, handle = -1;
    AVDictionary *opts = NULL;
    URLContext *io = NULL, *socket = NULL;
    av_log_set_level(AV_LOG_QUIET);
    snprintf(uri, sizeof(uri), "%s://127.0.0.1:%d", datagram ? "dtls" : "tls", port);
    if (server) av_dict_set(&opts, "listen", "1", 0);
    av_dict_set(&opts, "tls_verify", "0", 0);
    if (datagram) {
        av_dict_set(&opts, "mtu", "1200", 0);
        av_dict_set(&opts, "use_srtp", "1", 0);
    }
    for (int i = 4; i < argc; i++) {
        char *equals = strchr(argv[i], '=');
        *equals++ = 0;
        av_dict_set(&opts, argv[i], equals, 0);
    }
    if (external) {
        if (server) snprintf(transport, sizeof(transport), "udp://?localaddr=127.0.0.1&localport=%d&fifo_size=0&pkt_size=1200", port);
        else snprintf(transport, sizeof(transport), "udp://127.0.0.1:%d?localport=0&connect=1&fifo_size=0&pkt_size=1200", port);
        status = ffurl_open_whitelist(&socket, transport, AVIO_FLAG_READ_WRITE, NULL, NULL, NULL, NULL, NULL);
        if (status < 0) goto end;
        handle = ffurl_get_file_handle(socket);
        av_dict_set(&opts, "external_sock", "1", 0);
    }
    status = ffurl_open_whitelist(&io, uri, AVIO_FLAG_READ_WRITE, NULL, &opts, NULL, NULL, NULL);
    if (status < 0) goto end;
    if (external) {
        ff_tls_set_external_socket(io, socket);
        do { status = io->prot->url_handshake(io); } while (status > 0);
        if (status < 0) goto end;
    }
    if (datagram) {
        status = ff_dtls_export_materials(io, (char *)local, sizeof(local));
        if (status < 0) goto end;
    }
    if (server) {
        status = ffurl_read_complete(io, request, sizeof(request));
        if (status != sizeof(request) || memcmp(request, "probe:", 6)) goto end;
        answer[1] = !memcmp(request + 8, local, sizeof(local));
        status = ffurl_write(io, answer, sizeof(answer));
        if (status != sizeof(answer)) goto end;
        extra = io->prot->url_read(io, large, sizeof(large));
        status = ffurl_write(io, (const uint8_t *)"!", 1);
    } else {
        io->flags |= AVIO_FLAG_NONBLOCK;
        empty = io->prot->url_read(io, answer, sizeof(answer));
        io->flags &= ~AVIO_FLAG_NONBLOCK;
        memcpy(request + 8, local, sizeof(local));
        status = ffurl_write(io, request, sizeof(request));
        if (status != sizeof(request)) goto end;
        status = ffurl_read_complete(io, answer, sizeof(answer));
        if (status != sizeof(answer)) goto end;
        extra = io->prot->url_write(io, large, sizeof(large));
        status = ffurl_read_complete(io, large, 1);
        if (status == 1 && large[0] != '!') status = AVERROR_INVALIDDATA;
    }
end:
    ffurl_closep(&io);
    int retained = socket && fcntl(handle, F_GETFD) >= 0;
    ffurl_closep(&socket);
    av_dict_free(&opts);
    printf("status %d empty %d data %d matched %d retained %d\n", status, empty, extra, answer[1], retained);
    return 0;
}
