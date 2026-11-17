/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/error.h"

static void observe(int error)
{
    static const unsigned sizes[] = { 0, 1, 2, 7, 12, 13, 14, 21, 31, 48, 63, 64, 79 };
    for (unsigned i = 0; i < sizeof(sizes) / sizeof(*sizes); i++) {
        unsigned char buffer[96];
        memset(buffer, 0xa5, sizeof(buffer));
        errno = EBUSY;
        int status = av_strerror(error, (char *)buffer + 3, sizes[i]);
        int result[] = { status, errno };
        fwrite(result, sizeof(result), 1, stdout);
        fwrite(buffer, sizeof(buffer), 1, stdout);
        assert(buffer[2] == 0xa5 && buffer[3 + sizes[i]] == 0xa5);
    }
}
int main(void)
{
    const int codes[] = {
        AVERROR_BSF_NOT_FOUND, AVERROR_BUG, AVERROR_BUG2, AVERROR_BUFFER_TOO_SMALL,
        AVERROR_DECODER_NOT_FOUND, AVERROR_DEMUXER_NOT_FOUND, AVERROR_ENCODER_NOT_FOUND,
        AVERROR_EOF, AVERROR_EXIT, AVERROR_EXTERNAL, AVERROR_FILTER_NOT_FOUND,
        AVERROR_INPUT_CHANGED, AVERROR_INVALIDDATA, AVERROR_MUXER_NOT_FOUND,
        AVERROR_OPTION_NOT_FOUND, AVERROR_OUTPUT_CHANGED, AVERROR_PATCHWELCOME,
        AVERROR_PROTOCOL_NOT_FOUND, AVERROR_STREAM_NOT_FOUND, AVERROR_UNKNOWN,
        AVERROR_EXPERIMENTAL, AVERROR_INPUT_CHANGED | AVERROR_OUTPUT_CHANGED,
        AVERROR_HTTP_BAD_REQUEST, AVERROR_HTTP_UNAUTHORIZED, AVERROR_HTTP_FORBIDDEN,
        AVERROR_HTTP_NOT_FOUND, AVERROR_HTTP_TOO_MANY_REQUESTS, AVERROR_HTTP_OTHER_4XX,
        AVERROR_HTTP_SERVER_ERROR, INT_MIN, INT_MIN + 1, INT_MAX, -999999, 999999,
    };
    for (int i = -256; i <= 256; i++) observe(i);
    for (unsigned i = 0; i < sizeof(codes) / sizeof(*codes); i++) observe(codes[i]);
    assert(av_strerror(AVERROR_BUG, NULL, 0) == 0);
    return ferror(stdout);
}
