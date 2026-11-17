/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* An opaque formatting call begins with its allocation hold. Format strings,
 * variadic arguments and libc's time fields may point into that allocation. */
typedef struct ViveBPFormat {
    BPHold hold;
    const char *fmt;
    va_list args;
} ViveBPFormat;

typedef struct ViveBPTime {
    BPHold hold;
    const char *fmt;
    const struct tm *tm;
} ViveBPTime;

bool ff_vive_bp_vsnprintf(uint64_t job, uint64_t call, uint64_t room,
                          uint64_t *written)
{
    AVBPrint *buf = (AVBPrint *)(uintptr_t)job;
    ViveBPFormat *format = (ViveBPFormat *)(uintptr_t)call;
    va_list args;
    int count;
    va_copy(args, format->args);
    count = vsnprintf(room ? buf->str + buf->len : NULL, room, format->fmt, args);
    va_end(args);
    *written = (uint64_t)(int64_t)count;
    return true;
}

void av_vbprintf(AVBPrint *buf, const char *fmt, va_list args)
{
    ViveBPFormat format = { .hold = bp_hold_begin(buf), .fmt = fmt };
    va_copy(format.args, args);
    vive_bp_format((uintptr_t)buf, (uintptr_t)&format);
    va_end(format.args);
    bp_hold_end(&format.hold);
}

void av_bprintf(AVBPrint *buf, const char *fmt, ...)
{
    va_list args;
    va_start(args, fmt);
    av_vbprintf(buf, fmt, args);
    va_end(args);
}

bool ff_vive_bp_strftime(uint64_t job, uint64_t call, uint64_t room,
                         uint64_t *written)
{
    AVBPrint *buf = (AVBPrint *)(uintptr_t)job;
    const ViveBPTime *format = (const ViveBPTime *)(uintptr_t)call;
    *written = strftime(buf->str + buf->len, room, format->fmt, format->tm);
    return true;
}

bool ff_vive_bp_strftime_scratch(uint64_t call, uint8_t *scratch, size_t capacity,
                                 uint64_t *written)
{
    const ViveBPTime *format = (const ViveBPTime *)(uintptr_t)call;
    *written = strftime((char *)scratch, capacity, format->fmt, format->tm);
    return true;
}

void av_bprint_strftime(AVBPrint *buf, const char *fmt, const struct tm *tm)
{
    ViveBPTime format = { .hold = bp_hold_begin(buf), .fmt = fmt, .tm = tm };
    uint8_t scratch[1024];
    vive_bp_strftime((uintptr_t)buf, (uintptr_t)&format, strlen(fmt), scratch, sizeof(scratch));
    bp_hold_end(&format.hold);
}
