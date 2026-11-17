/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/opt.h"

int main(int argc, char **argv)
{
    URLContext *h = NULL;
    AVDictionary *options = NULL;
    int flags = AVIO_FLAG_WRITE | (atoi(argv[2]) ? AVFMT_FLAG_BITEXACT : 0);
    char *line = NULL;
    size_t capacity = 0;
    uint8_t data[65548];
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 3; i < argc; ++i) {
        char *split = strchr(argv[i], '=');
        *split = 0;
        av_dict_set(&options, argv[i], split + 1, 0);
    }
    int status = ffurl_open_whitelist(&h, argv[1], flags, NULL, &options, NULL, NULL, NULL);
    av_dict_free(&options);
    if (status < 0) {
        printf("open %d\n", status);
        return 0;
    }
    int64_t columns, rows;
    av_opt_get_int(h->priv_data, "l", 0, &columns);
    av_opt_get_int(h->priv_data, "d", 0, &rows);
    printf("open 0 %d %lld %lld\n", h->max_packet_size, (long long)columns, (long long)rows);
    while (getline(&line, &capacity, stdin) > 0 && line[0] == 'w') {
        char *text = line + 1;
        int size = 0;
        unsigned value;
        while (size < sizeof(data) && sscanf(text, "%2x", &value) == 1) {
            data[size++] = value;
            text += 2;
        }
        printf("write %d\n", h->prot->url_write(h, data, size));
    }
    free(line);
    printf("close %d\n", ffurl_closep(&h));
    return 0;
}
