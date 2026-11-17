/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against unmodified h264dec.c so both private entry points can
 * be called under identical decoder state. FATE exercises whole pictures. */
#include "libavcodec/h264dec.c"
#include "nals_adapter.h"

static char messages[4096];
static size_t written;
static unsigned seed = 0x8f315a02, prefix_cases, packet_cases, hardware_calls;
static unsigned draw(void) { return seed = seed * 1664525 + 1013904223; }

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    int n = vsnprintf(messages + written, sizeof(messages) - written, fmt, args);
    if (n > 0)
        written = FFMIN(written + (size_t)n, sizeof(messages) - 1);
}

static void prefixes(void)
{
    static H264Context h;
    AVCodecContext *avctx = avcodec_alloc_context3(NULL);
    H2645NAL units[13] = { 0 };
    uint8_t bytes[13][16 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
    const int kinds[] = { 1, 1, 2, 5, 6, 7, 8, 9, 10, 30 };
    h.avctx = avctx;
    h.pkt.nals = units;
    for (int trial = 0; trial < 16000; trial++) {
        char stock_log[sizeof(messages)];
        unsigned flags = draw();
        avctx->err_recognition = flags & 1 ? AV_EF_EXPLODE : 0;
        h.pkt.nb_nals = flags % (FF_ARRAY_ELEMS(units) + 1);
        for (int i = 0; i < h.pkt.nb_nals; i++) {
            units[i].type = kinds[(draw() >> 8) % FF_ARRAY_ELEMS(kinds)];
            units[i].size = draw() % 16;
            units[i].data = bytes[i];
            bytes[i][0] = units[i].type;
            for (int j = 1; j < 16; j++)
                bytes[i][j] = draw() >> 24;
        }
        h.picture_intra_only = -7;
        messages[written = 0] = 0;
        int a = get_last_needed_nal(&h), intra = h.picture_intra_only;
        strcpy(stock_log, messages);
        h.picture_intra_only = -7;
        messages[written = 0] = 0;
        int b = avc_last_needed(&h);
        if (a != b || intra != h.picture_intra_only || strcmp(stock_log, messages)) {
            fprintf(stderr, "frame-thread prefix case %d: last %d/%d, intra-only %d/%d\n",
                    trial, a, b, intra, h.picture_intra_only);
            exit(1);
        }
        prefix_cases++;
    }
    avcodec_free_context(&avctx);
}

typedef struct {
    int rc, frame, slice, ref, kind, avc, recovery, nal_count, next_poc, queued, l0, l1;
    unsigned hw_calls;
    int hw_type, hw_error;
    uint32_t hw_bytes;
    char logs[sizeof(messages)];
} Result;

static int parameters(AVCodecContext *avctx, int type, const uint8_t *data, uint32_t bytes)
{
    Result *r = avctx->opaque;
    r->hw_calls++;
    r->hw_type = type;
    r->hw_bytes = bytes;
    return r->hw_error;
}

static const FFHWAccel fake_hw = { .decode_params = parameters };

/* A baseline 16x16 IDR containing one unfiltered I_PCM macroblock. Use
 * nonzero samples so the slice payload needs no emulation-prevention bytes. */
static AVPacket *pcm(int parameters)
{
    static const uint8_t sets[] = {
        0,0,0,1, 0x67,0x42,0xc0,0x0a,0xda,0x79, 0,0,0,1, 0x68,0xce,0x3c,0x80,
    };
    static const uint8_t header[] = { 0,0,1, 0x65,0xb8,0x4a,0x0d,0 };
    int base = parameters ? sizeof(sets) : 0;
    AVPacket *p = av_packet_alloc();
    if (av_new_packet(p, base + sizeof(header) + 384 + 1) < 0)
        abort();
    memcpy(p->data, sets, base);
    memcpy(p->data + base, header, sizeof(header));
    memset(p->data + base + sizeof(header), 0x55, 384);
    p->data[p->size - 1] = 0x80;
    return p;
}

typedef struct {
    AVPacket *packet;
    int fail_at, events, rc, queued;
} SliceTrace;

static int start_frame(AVCodecContext *avctx, const AVBufferRef *ref, const uint8_t *data, uint32_t n)
{
    SliceTrace *t = avctx->opaque;
    if (ref != t->packet->buf || data != t->packet->data || n != t->packet->size)
        abort();
    t->events = 10 * t->events + 1;
    return t->fail_at == 1 ? AVERROR(EIO) : 0;
}

static int decode_slice(AVCodecContext *avctx, const uint8_t *data, uint32_t n)
{
    SliceTrace *t = avctx->opaque;
    if (data != t->packet->data + 3 || n != t->packet->size - 3)
        abort();
    t->events = 10 * t->events + 2;
    return t->fail_at == 2 ? AVERROR(EIO) : 0;
}

static const FFHWAccel slice_hw = { .start_frame = start_frame, .decode_slice = decode_slice };

static SliceTrace hardware_slice(int checked, int fail_at, int strict, AVPacket *warm, AVPacket *p)
{
    const AVCodec *c = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *avctx = avcodec_alloc_context3(c);
    AVFrame *frame = av_frame_alloc();
    avctx->thread_count = 1;
    if (avcodec_open2(avctx, c, NULL) < 0 || avcodec_send_packet(avctx, warm) < 0 ||
        avcodec_receive_frame(avctx, frame) < 0)
        abort();
    H264Context *h = avctx->priv_data;
    SliceTrace t = { .packet = p, .fail_at = fail_at };
    h->setup_finished = 0;
    avctx->err_recognition = strict ? AV_EF_EXPLODE : 0;
    avctx->opaque = &t;
    avctx->hwaccel = &slice_hw.p;
    t.rc = checked ? avc_decode_nals(h, p->buf, p->data, p->size)
                   : decode_nal_units(h, p->buf, p->data, p->size);
    t.queued = h->nb_slice_ctx_queued;
    avctx->hwaccel = NULL;
    av_frame_free(&frame);
    avcodec_free_context(&avctx);
    return t;
}

static void packet(Result *r, int checked, const uint8_t *buf, int size, unsigned flags)
{
    const AVCodec *decoder = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *avctx = avcodec_alloc_context3(decoder);
    avctx->thread_count = 1;
    avctx->err_recognition = flags & 1 ? AV_EF_EXPLODE : 0;
    avctx->skip_frame = flags & 2 ? AVDISCARD_NONREF : AVDISCARD_DEFAULT;
    if (flags & 4)
        avctx->flags2 |= AV_CODEC_FLAG2_CHUNKS;
    if (avcodec_open2(avctx, decoder, NULL) < 0)
        abort();
    H264Context *h = avctx->priv_data;
    h->nal_length_size = 4;
    h->is_avc = !!(flags & 8);
    h->setup_finished = !!(flags & 16);
    h->has_slice = 31;
    h->nal_unit_type = 29;
    memset(r, 0, sizeof(*r));
    if (flags & 32) {
        r->hw_error = flags & 64 ? AVERROR(EIO) : 0;
        avctx->opaque = r;
        avctx->hwaccel = &fake_hw.p;
    }
    messages[written = 0] = 0;
    r->rc = checked ? avc_decode_nals(h, NULL, buf, size) : decode_nal_units(h, NULL, buf, size);
    strcpy(r->logs, messages);
    r->frame = h->current_slice;
    r->slice = h->has_slice;
    r->ref = h->nal_ref_idc;
    r->kind = h->nal_unit_type;
    r->avc = h->is_avc;
    r->recovery = h->has_recovery_point;
    r->nal_count = h->pkt.nb_nals;
    r->next_poc = h->next_outputed_poc;
    r->queued = h->nb_slice_ctx_queued;
    r->l0 = h->slice_ctx->ref_count[0];
    r->l1 = h->slice_ctx->ref_count[1];
    avctx->hwaccel = NULL;
    avcodec_free_context(&avctx);
}

int main(void)
{
    static const struct {
        int size;
        uint8_t data[32 + AV_INPUT_BUFFER_PADDING_SIZE];
        int late_sei;
    } cases[] = {
        { 0, { 0 } },
        { 5, { 0,0,1, 0x65,0x98 } },                         /* inter-coded IDR */
        { 6, { 0,0,1, 0x41,0x80,0x80 } },                    /* missing PPS */
        { 6, { 0,0,1, 0x01,0x80,0x80 } },                    /* disposable slice */
        { 12, { 0,0,1,0x67,0x01,0x80, 0,0,1,0x68,0,0x80 } }, /* malformed parameter sets */
        { 9, { 0,0,0,1,0x69,0xf0,0,0,0 } },                  /* NALFF → Annex B */
        { 12, { 0,0,0,2,0x69,0xf0, 0,0,0,2,0x0c,0x80 } },    /* Annex B → NALFF */
        { 12, { 0,0,1,0x42,0x80, 0,0,1,0x1e,0x80,0,0 } },    /* partition + unknown */
        { 9, { 0,0,1,0x06,0x06,0x01,0xc0,0x80,0 }, 1 },      /* recovery point */
        { 7, { 0,0,0,6,0x68,0,0x80 } },                       /* truncated length */
    };
    av_log_set_callback(capture);
    prefixes();
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(cases); i++) {
        for (unsigned f = 0; f < 128; f++) {
            /* Completed setup is meaningful for a late SEI. The stock
             * decoder requires unfinished setup when queuing a first slice. */
            if ((f & 16) && !cases[i].late_sei)
                continue;
            Result stock, port;
            packet(&stock, 0, cases[i].data, cases[i].size, f);
            packet(&port, 1, cases[i].data, cases[i].size, f);
            if (memcmp(&stock, &port, sizeof(stock))) {
                fprintf(stderr, "input %u flags %u: status %d/%d; diagnostics\n%s\n%s\n",
                        i, f, stock.rc, port.rc, stock.logs, port.logs);
                return 1;
            }
            hardware_calls += port.hw_calls;
            packet_cases++;
        }
    }
    if (!hardware_calls)
        return 1;
    AVPacket *warm = pcm(1), *next = pcm(0);
    for (int fail = 0; fail < 3; fail++) {
        for (int strict = 0; strict < 2; strict++) {
            SliceTrace a = hardware_slice(0, fail, strict, warm, next);
            SliceTrace b = hardware_slice(1, fail, strict, warm, next);
            if (a.events != (fail == 1 ? 1 : 12) || a.events != b.events ||
                a.rc != b.rc || a.queued != b.queued)
                return 1;
        }
    }
    av_packet_free(&warm);
    av_packet_free(&next);
    printf("%u prefix decisions and %u packet transitions matched stock; "
           "%u simulated hardware parameter callbacks and 6 frame/slice histories\n",
           prefix_cases, packet_cases, hardware_calls);
    return 0;
}
