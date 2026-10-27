/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#ifndef FILTER_NAME
#define FILTER_NAME "mjpegadump"
#endif
#define INPUT_CODEC AV_CODEC_ID_MJPEG
#define __wrap_av_new_packet synthetic_new_packet
#define __wrap_av_packet_copy_props synthetic_copy_props
#define main packet_operations
#include "../h264_annexb/client.c"
#undef main
#undef __wrap_av_new_packet
#undef __wrap_av_packet_copy_props

int __wrap_av_new_packet(AVPacket *packet, int size)
{
    if (!fail('a'))
        return __real_av_new_packet(packet, size);
    av_max_alloc(1);
    int rc = __real_av_new_packet(packet, size);
    av_max_alloc(INT_MAX);
    return rc;
}

int __wrap_av_packet_copy_props(AVPacket *dst, const AVPacket *src)
{
    if (!fail('p'))
        return __real_av_packet_copy_props(dst, src);
    av_max_alloc(1);
    int rc = __real_av_packet_copy_props(dst, src);
    av_max_alloc(INT_MAX);
    return rc;
}

/* Original JPEG packets can exceed the OS limit for a single command-line argument. */
int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    FILE *file = fopen(argv[1], "r");
    if (!file)
        return 1;
    char **ops = NULL;
    size_t count = 1;
    char *line = NULL;
    size_t cap = 0;
    ssize_t n;
    while ((n = getline(&line, &cap, file)) >= 0) {
        if (n && line[n-1] == '\n')
            line[--n] = 0;
        ops = realloc(ops, (count+1) * sizeof(*ops));
        ops[count++] = line;
        line = NULL;
        cap = 0;
    }
    free(line);
    fclose(file);
    ops[0] = argv[0];
    int rc = packet_operations(count, ops);
    for (size_t i = 1; i < count; ++i)
        free(ops[i]);
    free(ops);
    return rc;
}
