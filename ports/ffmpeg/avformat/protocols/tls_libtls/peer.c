/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    URLContext *h = NULL;
    AVDictionary *options = NULL;
    int server = !strcmp(argv[1], "server"), status;
    av_log_set_level(AV_LOG_QUIET);
    if (server) av_dict_set(&options, "listen", "1", 0);
    av_dict_set(&options, "tls_verify", "0", 0);
    for (int i=3; i<argc; i++) {
        char *value = strchr(argv[i], '=');
        *value++ = 0;
        av_dict_set(&options, argv[i], value, 0);
    }
    status = ffurl_open_whitelist(&h, argv[2], AVIO_FLAG_READ_WRITE, NULL, &options, NULL, NULL, NULL);
    printf("open %d\n", status);
    if (status >= 0) {
        uint8_t bytes[11];
        int wrote = 0;
        if (!server) wrote = ffurl_write(h, (const uint8_t *)"client", 6);
        if (wrote >= 0) {
            int got = ffurl_read_complete(h, bytes, server ? 6 : 11);
            printf("read %d ", got);
            for (int i=0; i<got; i++) printf("%02x", bytes[i]);
            puts("");
            if (server && got > 0) wrote = ffurl_write(h, (const uint8_t *)"hello-world", 11);
        }
        printf("write %d\n", wrote);
    }
    av_dict_free(&options);
    printf("close %d\n", ffurl_closep(&h));
    return 0;
}
