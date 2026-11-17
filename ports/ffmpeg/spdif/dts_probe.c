/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compiled at the end of either actual spdifenc.c implementation. */
#include <stdarg.h>
#include <stdio.h>

static unsigned cases, notices, bursts;

static void capture(void *context, int level, const char *format, va_list arguments)
{
    if (level > AV_LOG_WARNING) return;
    printf("log %d ", level);
    vprintf(format, arguments);
    notices++;
}

static int packet(AVFormatContext *s, unsigned sync, int blocks, int freq, int core, int size,
                   int backing, int fail_alloc)
{
    IEC61937Context *c = s->priv_data;
    AVPacket *pkt = av_packet_alloc();
    uint8_t *p;
    av_assert0(pkt && av_new_packet(pkt, FFMAX(backing, size)) >= 0);
    p = pkt->data;
    for (int i = 0; i < FFMAX(backing, size); i++) p[i] = i * 21 + 37;
    AV_WB32(p, sync);
    int n = blocks - 1, len = core - 1;
    if (sync == DCA_SYNCWORD_CORE_BE || sync == DCA_SYNCWORD_CORE_LE) {
        p[4] = (n >> 6) & 1;
        p[5] = (n << 2) | ((len >> 12) & 3);
        p[6] = len >> 4;
        p[7] = len << 4;
        if (sync == DCA_SYNCWORD_CORE_LE) FFSWAP(uint8_t, p[4], p[5]);
    } else if (sync == DCA_SYNCWORD_CORE_14B_BE) {
        p[5] = (n >> 4) & 7;
        p[6] = (n << 2) & 63;
    } else {
        p[4] = (n >> 4) & 7;
        p[7] = (n << 2) & 63;
    }
    p[8] = freq << 2;
    pkt->size = size;
    c->out_buf = p;
    c->out_bytes = size;
    c->length_code = FFALIGN(size, 2) << 3;
    c->use_preamble = 1;
    c->extra_bswap = 0;
    if (fail_alloc) av_max_alloc(1);
    int result = spdif_header_dts(s, pkt);
    if (fail_alloc) av_max_alloc(SIZE_MAX);
    int source = c->out_buf == p ? 1 : (c->out_buf == c->hd_buf[0] ? 2 : 0);
    printf("packet %u %08x %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
           cases++, sync, blocks, freq, core, size, result, c->data_type, c->length_code, c->pkt_offset,
           c->out_bytes, c->use_preamble, c->extra_bswap, c->dtshd_skip, c->hd_buf_size, !!c->hd_buf[0], source);
    if (!result && source == 2) {
        fwrite(c->out_buf, 1, c->out_bytes, stdout);
        putchar('\n');
        bursts++;
    }
    av_packet_free(&pkt);
    return result;
}

int main(int argc, char **argv)
{
    static const uint32_t words[] = { DCA_SYNCWORD_CORE_BE, DCA_SYNCWORD_CORE_LE,
        DCA_SYNCWORD_CORE_14B_BE, DCA_SYNCWORD_CORE_14B_LE, DCA_SYNCWORD_SUBSTREAM, 0x11223344 };
    static const int samples[] = {16, 32, 64};
    static const int rates[] = {0, 8000, 11025, 32000, 44100, 48000, 96000, 192000, 384000, 768000};
    static const int fallback[] = {-1, 0, 1, 60, INT_MAX};
    IEC61937Context c = {0};
    AVFormatContext *s = avformat_alloc_context();
    av_assert0(s);
    s->priv_data = &c;
    av_log_set_callback(capture);
    if (argc > 1) {
        /* A malformed core length can exceed even the allocated input padding.
         * A refused burst must leave the reusable HD buffer available. */
        c.dtshd_rate = 48000;
        c.dtshd_fallback = -1;
        c.dtshd_skip = 1;
        int result = packet(s, words[0], 16, 13, 9000, 12, 12, 0);
        av_assert0(result == AVERROR_INVALIDDATA);
        c.dtshd_skip = 0;
        result = packet(s, words[0], 16, 13, 25, 32, 32, 0);
        av_assert0(result == 0);
        av_freep(&c.hd_buf[0]);
        s->priv_data = NULL;
        avformat_free_context(s);
        return 0;
    }
    for (int w = 0; w < FF_ARRAY_ELEMS(words); w++) {
        for (int n = 1; n <= 128; n++) packet(s, words[w], n, 13, 44, 44, 44, 0);
        for (int n = 0; n < 9; n++) packet(s, words[w], 16, 13, 20, n, 16, 0);
    }
    for (int w = 0; w < 4; w++)
        for (int i = 0; i < FF_ARRAY_ELEMS(samples); i++) {
            int offset = samples[i] << 7;
            for (int n = offset - 9; n <= offset + 2; n++) {
                packet(s, words[w], samples[i], 13, n, n, n, 0);
                packet(s, words[w], samples[i], 13, n - 11, n, n, 0);
            }
        }
    for (int r = 0; r < FF_ARRAY_ELEMS(rates); r++) {
        c.dtshd_rate = rates[r];
        for (int code = 0; code < 16; code++) {
            for (int n = 8; n <= 128; n *= 2)
                packet(s, words[0], n, code, 31, 84, 84, 0);
        }
        for (int w = 1; w < FF_ARRAY_ELEMS(words); w++) packet(s, words[w], 32, 13, 20, 27, 27, 0);
    }
    c.dtshd_rate = 48000;
    for (int i = 0; i < FF_ARRAY_ELEMS(fallback); i++) {
        c.dtshd_skip = 0;
        c.dtshd_fallback = fallback[i];
        packet(s, words[0], 16, 13, 67, 2040, 2040, 0);
        /* The stored buffer may include readable packet padding. The old
         * fallback still copies its declared core extent from that buffer. */
        packet(s, words[0], 16, 13, 26, 15, 40, 0);
        for (int n = 0; n < 96; n++) packet(s, words[0], 16, 13, 29, 43, 43, 0);
    }
    c.dtshd_skip = 0;
    c.dtshd_fallback = 0;
    av_freep(&c.hd_buf[0]);
    c.hd_buf_size = 0;
    packet(s, words[0], 16, 13, 29, 43, 43, 1);
    packet(s, words[0], 16, 13, 29, 43, 43, 0);
    packet(s, words[0], 16, 13, 29, 43, 43, 1);
    packet(s, words[0], 16, 13, 145, 240, 240, 1);
    packet(s, words[0], 16, 13, 29, 43, 43, 0);
    printf("summary %u %u %u\n", cases, notices, bursts);
    av_freep(&c.hd_buf[0]);
    s->priv_data = NULL;
    avformat_free_context(s);
    return 0;
}
