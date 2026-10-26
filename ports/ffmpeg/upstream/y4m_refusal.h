/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only interposer. The unmodified checked export bodies are linked under
 * private names; each independently selected fault affects just one result. */
#include "y4m_vive.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *fault_for(const char *stage)
{
    const char *selected = getenv("VIVE_Y4M_STAGE");
    fprintf(stderr, "Y4M-CALL %s\n", stage);
    if (selected && !strcmp(selected, stage)) {
        const char *fault = getenv("VIVE_Y4M_FAULT");
        fprintf(stderr, "Y4M-FAULT %s %s\n", stage, fault);
        return fault;
    }
    return NULL;
}

#define WRAP(name, params, args)                                      \
    bool checked_y4m_##name params;                                   \
    bool vive_y4m_##name params                                       \
    {                                                                 \
        const char *fault = fault_for(#name);                          \
        if (fault && !strcmp(fault, "refuse")) return false;          \
        if (!checked_y4m_##name args) return false;                   \
        if (fault && !strcmp(fault, "short")) --*result;              \
        if (fault && !strcmp(fault, "zero")) *result = 0;             \
        if (fault && !strcmp(fault, "overflow")) *result = UINT64_MAX;\
        return true;                                                  \
    }

WRAP(select, (const uint8_t *line, size_t n, uint8_t *info, size_t cap, uint64_t *result),
             (line, n, info, cap, result))
WRAP(size, (uint64_t w, uint64_t h, uint64_t *result), (w, h, result))
WRAP(packet, (const uint8_t *line, size_t n, uint64_t base, uint64_t pos, uint64_t size,
              uint64_t *result), (line, n, base, pos, size, result))
WRAP(seek, (uint64_t base, uint64_t size, uint64_t pts, uint64_t backward, uint64_t *result),
           (base, size, pts, backward, result))
WRAP(plane, (uint64_t w, uint64_t h, uint64_t plane, uint64_t *result), (w, h, plane, result))
WRAP(write_header, (uint8_t *buf, size_t cap, uint64_t w, uint64_t h, uint64_t fn, uint64_t fd,
                    uint64_t an, uint64_t ad, uint64_t chroma, uint64_t *result),
                   (buf, cap, w, h, fn, fd, an, ad, chroma, result))
WRAP(write_frame, (uint8_t *buf, size_t cap, uint64_t *result), (buf, cap, result))
WRAP(range, (uint8_t *buf, size_t cap, uint64_t length, uint64_t range, uint64_t *result),
            (buf, cap, length, range, result))

#ifdef Y4M_CALLBACK_CLIENT
#include "libavformat/demux.h"

/* Use the registered callback directly to expose its return code before
 * generic demux/seek logic can retry another path or translate it to EOF. */
int main(int argc, char **argv)
{
    AVFormatContext *s = NULL;
    const AVInputFormat *format = av_find_input_format("yuv4mpegpipe");
    int rc = avformat_open_input(&s, argv[2], format, NULL);
    if (rc < 0 || !strcmp(argv[1], "open")) {
        printf("%d\n", rc);
    } else if (!strcmp(argv[1], "range")) {
        printf("%d %d\n", rc, s->streams[0]->codecpar->color_range);
    } else if (!strcmp(argv[1], "packet")) {
        AVPacket *pkt = av_packet_alloc();
        rc = ffifmt(s->iformat)->read_packet(s, pkt);
        printf("%d %d %lld\n", rc, pkt->size, (long long)pkt->pts);
        av_packet_free(&pkt);
    } else {
        int flags = !strcmp(argv[1], "backward") ? AVSEEK_FLAG_BACKWARD : 0;
        rc = ffifmt(s->iformat)->read_seek(s, 0, 2, flags);
        printf("%d %lld\n", rc, (long long)avio_tell(s->pb));
    }
    avformat_close_input(&s);
    return 0;
}
#endif
