/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avstring.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavformat/http.h"
#include "libavformat/httpauth.h"
#include "libavformat/url.h"

static void read_bytes(URLContext *io)
{
    uint8_t data[5];
    int n = ffurl_read_complete(io, data, sizeof(data));
    printf("read %d ", n);
    for (int i = 0; i < n; i++) printf("%02x", data[i]);
    puts("");
}

static void prop(URLContext *io, const char *name)
{
    uint8_t *value = NULL;
    int ret = av_opt_get(io->priv_data, name, 0, &value);
    printf("%s %d %s\n", name, ret, value ? (const char *)value : "");
    av_free(value);
}

int main(int argc, char **argv)
{
    av_log_set_level(getenv("VIVE_PROTOCOL_TEST_LOG") ? AV_LOG_TRACE : AV_LOG_QUIET);
    if (!strcmp(argv[1], "auth")) {
        HTTPAuthState s = {0};
        for (int i = 5; i + 1 < argc; i += 2) ff_http_auth_handle_header(&s, argv[i], argv[i+1]);
        printf("state %d %d %s|%s|%s|%s|%s\n", s.auth_type, s.stale, s.realm, s.digest_params.nonce,
               s.digest_params.algorithm, s.digest_params.qop, s.digest_params.opaque);
        for (int i = 0; i < 2; i++) {
            char *result = ff_http_auth_create_response(&s, argv[2], argv[3], argv[4]);
            printf("%d %d %s\n", s.stale, s.digest_params.nc, result ? result : "-");
            av_free(result);
        }
        return 0;
    }
    URLContext *io = NULL;
    AVDictionary *opts = NULL;
    int flags = AVIO_FLAG_READ, listening = !strcmp(argv[1], "serve");
    if (listening) {
        flags = !strcmp(argv[4], "r") ? AVIO_FLAG_READ : AVIO_FLAG_WRITE;
        av_dict_set(&opts, "listen", argv[3], 0);
        if (atoi(argv[3]) == 2) av_dict_set(&opts, "chunked_post", "0", 0);
        av_dict_set(&opts, "content_type", "application/vive-fixture", 0);
        if (argc > 7) {
            av_dict_set(&opts, "cert_file", argv[6], 0);
            av_dict_set(&opts, "key_file", argv[7], 0);
            av_dict_set(&opts, "protocol_whitelist", "https,http,tls,tcp,file,httpproxy", 0);
        }
    } else if (!strcmp(argv[1], "reuse")) av_dict_set(&opts, "multiple_requests", "1", 0);
    int ret = ffurl_open_whitelist(&io, argv[2], flags, NULL, &opts, NULL, NULL, NULL);
    av_dict_free(&opts);
    printf("open %d\n", ret);
    if (ret < 0) return 0;
    if (listening) {
        if (atoi(argv[3]) == 2) {
            URLContext *child = NULL;
            ret = ffurl_accept(io, &child);
            printf("accept %d\n", ret);
            if (ret == 0) {
                ffurl_closep(&io);
                io = child;
                do {
                    ret = ffurl_handshake(io);
                    printf("handshake %d\n", ret);
                    if (ret == 1) av_opt_set_int(io->priv_data, "reply_code", atoi(argv[5]), 0);
                } while (ret > 0);
            }
        }
        if (ret == 0) {
            prop(io, "resource"); prop(io, "method");
            printf("size %"PRId64"\n", ffurl_seek(io, 0, AVSEEK_SIZE));
            if (flags == AVIO_FLAG_READ) read_bytes(io);
            else printf("write %d\n", ffurl_write(io, (const uint8_t *)"Vive!", 5));
        }
    } else if (!strcmp(argv[1], "reuse")) {
        read_bytes(io);
        for (int i = 3; i < argc; i++) {
            ret = ff_http_do_new_request2(io, argv[i], NULL);
            printf("new %d\n", ret);
            if (ret >= 0) read_bytes(io);
        }
    } else {
        prop(io, "http_version"); prop(io, "mime_type"); prop(io, "cookies");
        prop(io, "icy_metadata_headers"); read_bytes(io); read_bytes(io);
        prop(io, "icy_metadata_packet");
    }
    printf("close %d\n", ffurl_closep(&io));
    return 0;
}
