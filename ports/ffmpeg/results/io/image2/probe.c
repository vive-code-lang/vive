/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Portable adaptation of Terra Research's in-process image2 descriptor probe. */
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <libavformat/avformat.h>

static int count_fds(void)
{
#ifdef __APPLE__
    const char *path = "/dev/fd";
#else
    const char *path = "/proc/self/fd";
#endif
    DIR *dir = opendir(path);
    if (!dir) {
        perror(path);
        exit(1);
    }
    int count = 0;
    struct dirent *entry;
    while ((entry = readdir(dir)))
        if (strcmp(entry->d_name, ".") && strcmp(entry->d_name, ".."))
            ++count;
    closedir(dir);
    return count;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    int initial = count_fds();
    for (int i = 0; i < 8; ++i) {
        AVFormatContext *input = NULL;
        AVPacket *packet = av_packet_alloc();
        if (!packet)
            return 1;
        int opened = avformat_open_input(&input, argv[1], NULL, NULL);
        int rc = opened < 0 ? opened : av_read_frame(input, packet);
        printf("{\"iteration\":%d,\"opened\":%d,\"format\":\"%s\",\"read_rc\":%d,"
               "\"packet_size\":%d,\"packet_hex\":\"", i, opened,
               input ? input->iformat->name : "", rc, packet->size);
        if (packet->size <= 32)
            for (int j = 0; j < packet->size; ++j)
                printf("%02x", packet->data[j]);
        av_packet_free(&packet);
        avformat_close_input(&input);
        int after = count_fds();
        printf("\",\"fds_after_close\":%d,\"fd_delta\":%d}\n", after, after - initial);
    }
    return 0;
}
