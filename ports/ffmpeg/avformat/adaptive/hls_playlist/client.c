/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include "libavformat/hlsplaylist.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

int main(void)
{
    AVFormatContext *fmt = avformat_alloc_context();
    AVStream *stream = avformat_new_stream(fmt, NULL);
    static const int modes[] = { FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD };
    av_log_set_level(AV_LOG_QUIET);
    if (!stream)
        return 1;
    stream->codecpar->width = 1280;
    stream->codecpar->height = 720;
    for (int mode = 0; mode < 4; mode++) {
        if (fesetround(modes[mode]))
            return 1;
        for (int mask = 0; mask < 64; mask++) {
            AVIOContext *io;
            uint8_t *bytes;
            const char *opt = mask & 1 ? "" : NULL;
            const char *tag = mask & 2 ? "eng" : opt;
            double epoch = mask & 1 ? 1733787000.1235 : -0.49;
            int rc, size;
            if (avio_open_dyn_buf(&io) < 0)
                return 1;
            ff_hls_write_playlist_header(io, 7, mask % 4 - 1, 6, INT64_MAX - mask,
                                         mask % 4, mask & 1);
            ff_hls_write_audio_rendition(io, "2", "audio.m3u8", tag, mask - 3,
                                         mask & 4, mask & 8 ? 6 : 0);
            ff_hls_write_subtitle_rendition(io, "cc", "sub.m3u8", tag, opt, -2, mask & 8);
            ff_hls_write_stream_info(mask & 1 ? stream : NULL, io, mask == 0 ? 0 : 12450,
                                     mask & 2 ? 500 : 0, "main.m3u8", tag, tag, tag, opt);
            ff_hls_write_init_file(io, "init.mp4", mask & 4, 4294967296, 3);
            rc = ff_hls_write_file_entry(io, mask & 1, mask & 2, mask & 4 ? 2.5 : 1.2275,
                                         mask & 8, 123, 456, mask & 1 ? "http://site/" : NULL,
                                         mask == 0 ? NULL : "seg.ts", mask & 16 ? &epoch : NULL,
                                         22, 12, mask & 32);
            ff_hls_write_end_list(io);
            size = avio_close_dyn_buf(io, &bytes);
            if (size < 0 || fwrite(&rc, sizeof(rc), 1, stdout) != 1 ||
                fwrite(&epoch, sizeof(epoch), 1, stdout) != 1 ||
                fwrite(bytes, 1, size, stdout) != (size_t)size)
                return 1;
            av_free(bytes);
        }
    }
    avformat_free_context(fmt);
    return 0;
}
