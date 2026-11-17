/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe registered URL callbacks without AVIO's read-ahead or seek cache. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavformat/url.h"

int main(int argc, char **argv)
{
    AVDictionary *options = NULL;
    URLContext *io = NULL;
    int first = 2;
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "@dir")) {
        AVIODirContext *dir = NULL;
        AVIODirEntry *entry;
        int status = avio_open_dir(&dir, argv[2], NULL);
        printf("opendir %d\n", status);
        if (status < 0) return 0;
        while ((status = avio_read_dir(dir, &entry)) >= 0 && entry) {
            printf("entry %s %d %"PRId64" %"PRId64" %"PRId64"\n", entry->name, entry->type,
                   entry->filemode, entry->size, entry->modification_timestamp);
            avio_free_directory_entry(&entry);
        }
        printf("end %d close %d\n", status, avio_close_dir(&dir));
        return 0;
    }
    if (!strcmp(argv[1], "@move")) {
        printf("move %d\n", ffurl_move(argv[2], argv[3]));
        return 0;
    }
    if (!strcmp(argv[1], "@delete")) {
        printf("delete %d\n", ffurl_delete(argv[2]));
        return 0;
    }
    while (first < argc && !strncmp(argv[first], "opt:", 4)) {
        char *key = argv[first++] + 4;
        char *value = strchr(key, '=');
        *value++ = 0;
        av_dict_set(&options, key, value, 0);
    }
    int flags = first < argc && !strcmp(argv[first], "write") ? AVIO_FLAG_WRITE : AVIO_FLAG_READ;
    first += flags == AVIO_FLAG_WRITE;
    int ret = ffurl_open_whitelist(&io, argv[1], flags, NULL, &options, NULL, NULL, NULL);
    av_dict_free(&options);
    printf("open %d\n", ret);
    if (ret < 0) return 0;
    printf("stream %d packet %d/%d\n", io->is_streamed, io->min_packet_size, io->max_packet_size);
    for (int i = first; i < argc; i++) {
        char op = argv[i][0];
        char *arg = argv[i] + 1;
        int64_t n = strtoll(arg, NULL, 10);
        if (op == 'r') {
            uint8_t *p = av_malloc(n + 1);
            int got = io->prot->url_read(io, p, n);
            printf("read %d ", got);
            for (int j = 0; j < got; j++) printf("%02x", p[j]);
            puts("");
            av_free(p);
        } else if (op == 'w') {
            printf("write %d\n", io->prot->url_write(io, (const uint8_t *)arg, strlen(arg)));
        } else if (op == 'a') {
            printf("check %d\n", io->prot->url_check(io, n));
        } else {
            int whence = op == 's' ? SEEK_SET : op == 'c' ? SEEK_CUR : op == 'e' ? SEEK_END : AVSEEK_SIZE;
            printf("seek %"PRId64"\n", ffurl_seek(io, n, whence));
        }
    }
    printf("close %d\n", ffurl_closep(&io));
    return 0;
}
