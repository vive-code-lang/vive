/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Call the public RIFF helpers with registered custom AVIO and dictionaries. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/riff.h"
#include "libavutil/common.h"
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct Memory {
    uint8_t data[4096];
    int n, at, step, fault, id, mutate, observed;
    AVFormatContext *s;
    AVIOContext *redirect;
} Memory;

static void trace(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) { fputs("log ", stdout); vprintf(fmt, args); }
}

static int read_bytes(void *opaque, uint8_t *dst, int n)
{
    Memory *m = opaque;
    int got = FFMIN(n, FFMIN(m->n - m->at, m->step));
    if (m->fault >= 0) {
        if (m->at >= m->fault) got = AVERROR(EIO);
        else got = FFMIN(got, m->fault - m->at);
    }
    if (!got) got = AVERROR_EOF;
    printf("read %d %d %d\n", m->at, n, got);
    if (got > 0) { memcpy(dst, m->data + m->at, got); m->at += got; }
    return got;
}

static int64_t seek_bytes(void *opaque, int64_t pos, int whence)
{
    Memory *m = opaque;
    if (whence == AVSEEK_SIZE) return m->n;
    if (whence == SEEK_CUR) pos += m->at;
    if (whence == SEEK_END) pos += m->n;
    printf("seek %d %"PRId64"\n", m->id, pos);
    if (pos < 0 || pos > (int64_t)sizeof(m->data)) return AVERROR(EINVAL);
    return m->at = (int)pos;
}

static int write_bytes(void *opaque, const uint8_t *p, int n)
{
    Memory *m = opaque;
    int done = n;
    if (m->fault >= 0)
        done = m->at >= m->fault ? AVERROR(EIO) : FFMIN(n, m->fault - m->at);
    printf("write %d %d %d %d\n", m->id, m->at, n, done);
    if (done > 0) {
        if ((size_t)m->at + done > sizeof(m->data)) abort();
        memcpy(m->data + m->at, p, done); m->at += done;
        m->n = FFMAX(m->n, m->at);
        if (!m->observed && m->mutate && m->n >= 4 && !memcmp(m->data, "LIST", 4)) {
            m->observed = 1;
            av_dict_set(&m->s->metadata, "ISFT", NULL, 0);
            av_dict_set(&m->s->metadata, "IARL", "added", 0);
            av_dict_set(&m->s->metadata, "ITCH", "tech", 0);
            if (m->mutate == 2) m->s->pb = m->redirect;
        }
    }
    return done;
}

static AVIOContext *context(Memory *m, int size, int writing, int seeks)
{
    return avio_alloc_context(av_malloc(size), size, writing, m, writing ? NULL : read_bytes,
                              writing ? write_bytes : NULL, seeks ? seek_bytes : NULL);
}

static void release(AVIOContext **p)
{
    av_freep(&(*p)->buffer);
    avio_context_free(p);
}

static void field(Memory *m, uint32_t tag, uint32_t size, const void *data, int actual)
{
    for (int i = 0; i < 4; ++i) m->data[m->n++] = tag >> (8*i);
    for (int i = 0; i < 4; ++i) m->data[m->n++] = size >> (8*i);
    if (actual) memcpy(m->data + m->n, data, actual);
    m->n += actual;
}

static void read_case(int mode, int cut, int cap, int seekable, int fault, int refuse)
{
    AVFormatContext *s = avformat_alloc_context();
    Memory m = { .step = cap == 1 ? 1 : 7, .fault = fault };
    av_dict_set(&s->metadata, "seed", "present", 0);
    field(&m, MKTAG('I','A','R','T'), 3, "ab\0", mode == 1 ? 3 : 4);
    field(&m, MKTAG('I','A','R','T'), 4, "last", 4);
    if (mode == 2) field(&m, 0, 2, "xy", 2);
    else if (mode == 3) field(&m, 0, 0, NULL, 0);
    else if (mode == 4) field(&m, MKTAG('I','C','M','T'), UINT32_MAX, "x", 1);
    else if (mode == 5) field(&m, MKTAG('I','G','N','R'), 31, "rock", 4);
    else if (mode == 6) field(&m, MKTAG('x',0,0,'y'), 1, "\xff\0", 2);
    else field(&m, MKTAG('I','S','F','T'), 4, "vive", 4);
    int declared = m.n;
    if (mode == 7) declared = -17;
    if (mode == 8) declared += 93;
    if (cut >= 0 && cut < m.n) m.n = cut;
    s->pb = context(&m, cap, 0, seekable);
    printf("R %d %d %d %d %d %d\n", mode, cut, cap, seekable, fault, refuse);
    if (refuse) av_max_alloc(1);
    int rc = ff_read_riff_info(s, declared);
    av_max_alloc(INT_MAX);
    printf("result %d %"PRId64" %d %d\n", rc, avio_tell(s->pb), s->pb->eof_reached, s->pb->error);
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(s->metadata, e))) printf("kv %s=%s\n", e->key, e->value);
    release(&s->pb);
    avformat_free_context(s);
}

static void output_case(int cap, int direct, int seekable, int change, int fault)
{
    AVFormatContext *s = avformat_alloc_context();
    Memory a = { .id = 1, .fault = fault, .s = s, .mutate = change };
    Memory b = { .id = 2, .fault = -1, .s = s };
    AVIOContext *first = context(&a, cap, 1, seekable), *second = context(&b, 1, 1, 1);
    a.redirect = second; first->direct = direct; s->pb = first;
    av_dict_set(&s->metadata, "artist", "a", 0); av_dict_set(&s->metadata, "ISFT", "untouched", 0);
    av_dict_set(&s->metadata, "track", "5", 0); av_dict_set(&s->metadata, "inAM", "ignored-case", 0);
    av_dict_set(&s->metadata, "IGNR", "", 0);
    printf("W %d %d %d %d %d\n", cap, direct, seekable, change, fault);
    ff_riff_write_info_tag(first, NULL, "");
    ff_riff_write_info(s);
    int64_t mark = ff_start_tag(first, "odd ");
    avio_w8(first, 17);
    ff_end_tag(first, mark);
    avio_flush(first); avio_flush(second);
    printf("IO %d %d %d %d %d %d\n", a.n, b.n, a.at, b.at, first->error, second->error);
    fwrite(a.data,1,a.n,stdout); fwrite(b.data,1,b.n,stdout); puts("");
    s->pb = NULL; release(&first); release(&second); avformat_free_context(s);
}

int main(void)
{
    av_log_set_callback(trace);
    for (int mode=0; mode<9; ++mode) for (int cut=-1; cut<43; cut+=3)
        for (int k=0; k<3; ++k)
            read_case(mode,cut,k ? 11 : 1,k>0,k==2 ? 17 : -1,cut==11);
    for (int i=0; i<2; ++i) for (int direct=0;direct<2;++direct) for(int seeks=0;seeks<2;++seeks)
        for(int change=0;change<3;++change) for(int fault=-1;fault<=1;fault++)
            output_case(i ? 64:1,direct,seeks,change,fault<0 ? -1 : 4+fault*16);
    return 0;
}
