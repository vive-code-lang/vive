/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavcodec/avcodec.h"
#include "libavformat/evc.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static void trace(void *ctx, int level, const char *fmt, va_list args)
{
    if (level == AV_LOG_TRACE)
        vfprintf(stderr, fmt, args);
}

int main(void)
{
    uint8_t head[9];
    av_log_set_callback(trace);
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        int size = AV_RB32(head);
        unsigned allocation_limit = AV_RB32(head + 5);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE), *out;
        AVIOContext *pb;
        int status, length, io_status;
        if (!data || fread(data, 1, size, stdin) != size || avio_open_dyn_buf(&pb) < 0)
            return 2;
        if (allocation_limit)
            av_max_alloc(allocation_limit);
        status = ff_isom_write_evcc(pb, data, size, head[4]);
        av_max_alloc(INT_MAX);
        io_status = pb->error;
        length = avio_close_dyn_buf(pb, &out);
        uint8_t result[12];
        AV_WB32(result, status);
        AV_WB32(result + 4, io_status);
        AV_WB32(result + 8, length);
        fwrite(result, 1, sizeof(result), stdout);
        if (length > 0)
            fwrite(out, 1, length, stdout);
        av_free(out);
        av_free(data);
    }
    return ferror(stdin) || ferror(stdout);
}
