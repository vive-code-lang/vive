/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_ftp.h>

typedef struct FTPReply {
    FTPContext *ftp;
    AVBPrint *text;
} FTPReply;

bool ff_vive_ftp_control_read(uint64_t ref, uint8_t *data, size_t size, uint64_t *status)
{
    *status = ffurl_read(((FTPContext *)(uintptr_t)ref)->conn_control, data, (int)size);
    return true;
}

bool ff_vive_ftp_read_line(uint64_t ref, uint8_t *line, size_t size, uint64_t *status)
{
    FTPContext *s = ((FTPReply *)(uintptr_t)ref)->ftp;
    size_t first = s->control_buf_ptr ? s->control_buf_ptr - s->control_buffer : 0;
    size_t last = s->control_buf_end ? s->control_buf_end - s->control_buffer : 0;
    uint64_t pos, end;
    if (!vive_url_ftp_line((uintptr_t)s, line, size, s->control_buffer, sizeof(s->control_buffer),
                           first, last, status, &pos, &end))
        return false;
    s->control_buf_ptr = s->control_buffer + pos;
    s->control_buf_end = s->control_buffer + end;
    return true;
}

bool ff_vive_ftp_record_line(uint64_t ref, const uint8_t *line, size_t size, uint64_t include)
{
    FTPReply *reply = (FTPReply *)(uintptr_t)ref;
    av_log(reply->ftp, AV_LOG_DEBUG, "%.*s\n", (int)size, line);
    if (reply->text && include)
        av_bprintf(reply->text, "%.*s\r\n", (int)size, line);
    return true;
}

static int ftp_status_text(FTPContext *s, char **line, const uint8_t *codes, size_t count)
{
    AVBPrint text;
    uint8_t buf[CONTROL_BUFFER_SIZE];
    uint64_t status;
    FTPReply reply = { s, line ? &text : NULL };
    if (line) av_bprint_init(&text, 0, AV_BPRINT_SIZE_AUTOMATIC);
    if (!vive_url_ftp_reply((uintptr_t)&reply, buf, sizeof(buf), codes, count, &status))
        status = AVERROR_BUG;
    if (line) av_bprint_finalize(&text, (int)status < 0 ? NULL : line);
    return (int)status;
}
