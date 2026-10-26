/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "parallel.h"

#include <errno.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <libavformat/avio.h>
#include <libavutil/error.h>
#include <libavutil/opt.h>

/* In FFmpeg 8.1.1 both admitted protocols, fd and pipe, expose the descriptor
   they duplicated as an AVOption. FFmpeg still owns that fd and closes it. */
static int read_pipe(void *url_context, uint8_t *buffer, int size)
{
    int64_t fd;
    int rc = av_opt_get_int(url_context, "fd", AV_OPT_SEARCH_CHILDREN, &fd);
    if (rc < 0) return rc;
    struct pollfd fds[] = {{(int)fd, POLLIN, 0}, {vp_cancel_fd(), POLLIN, 0}};
    for (;;) {
#ifdef VIVE_RECODE_TESTS
        if (getenv("VIVE_PARALLEL_TRACE") && poll(fds, 2, 0) == 0)
            fputs("VIVE_PARALLEL io wait\n", stderr);
#endif
        rc = poll(fds, 2, -1);
        if (rc < 0) {
            if (errno == EINTR) continue;
            return AVERROR(errno);
        }
        if (fds[1].revents) {
#ifdef VIVE_RECODE_TESTS
            if (getenv("VIVE_PARALLEL_TRACE")) fputs("VIVE_PARALLEL io cancel\n", stderr);
#endif
            return AVERROR_EXIT;
        }
        ssize_t got = read(fds[0].fd, buffer, size);
        if (got > 0) return (int)got;
        if (!got) return AVERROR_EOF;
        if (errno != EINTR && errno != EAGAIN) return AVERROR(errno);
    }
}

void vp_watch_pipe(AVIOContext *io)
{
    if (!io->seekable && vp_cancel_fd() >= 0)
        io->read_packet = read_pipe;
}
