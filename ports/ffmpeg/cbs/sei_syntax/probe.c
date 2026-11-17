/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_sei.h"
#include "libavutil/intreadwrite.h"

static void log_line(void *unused, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, ap);
    }
}
static void field(char op, int at, int n, const char *name, const int *subs, int64_t value)
{
    printf("%c %d %d %s", op, at, n, name);
    if (subs)
        for (int i = 1; i <= *subs; ++i) printf(" %d", subs[i]);
    printf(" = %"PRId64"\n", value);
}
static void on_read(void *u, GetBitContext *gb, int n, const char *name, const int *s, int64_t v)
{ field('r', get_bits_count(gb), n, name, s, v); }
static void on_write(void *u, PutBitContext *pb, int n, const char *name, const int *s, int64_t v)
{ field('w', put_bits_count(pb), n, name, s, v); }

/* User data retains the country code or UUID at the start of its native
 * reference. Applications see a slice immediately following that prefix. */
static void inspect(SEIRawMessage *m, int mutate)
{
    printf("msg %u %u %zu %d %d\n", m->payload_type, m->payload_size, m->extension_bit_length,
           !!m->payload_ref, !!m->extension_data);
    if (m->payload_type == 4) {
        SEIRawUserDataRegistered *d = m->payload;
        printf("registered %zu %td\n", d->data_length, d->data - d->data_ref);
        fwrite(d->data_ref, 1, (d->data - d->data_ref) + d->data_length, stdout);
        if (mutate) d->data = NULL;
    } else if (m->payload_type == 5) {
        SEIRawUserDataUnregistered *d = m->payload;
        printf("unregistered %zu %td\n", d->data_length, d->data - d->data_ref);
        fwrite(d->data_ref, 1, (d->data - d->data_ref) + d->data_length, stdout);
        if (mutate && d->data_length) --d->data_length;
    } else if (mutate && m->payload_type == 148) {
        ((SEIRawAmbientViewingEnvironment *)m->payload)->ambient_light_x = UINT16_MAX;
    }
}

int main(void)
{
    static const enum AVCodecID codecs[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC };
    av_log_set_callback(log_line);
    uint8_t row[14];
    while (fread(row, 1, sizeof(row), stdin) == sizeof(row)) {
        unsigned type = AV_RB32(row + 2), bits = AV_RB16(row + 6);
        unsigned cap = AV_RB16(row + 8), declared = AV_RB16(row + 10), size = AV_RB16(row + 12);
        int is_list = row[1] & 1, mutate = row[1] & 2;
        uint8_t *in = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        uint8_t *out = av_mallocz(cap + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!in || !out || fread(in, 1, size, stdin) != size) return 1;
        CodedBitstreamContext *ctx = NULL;
        if (ff_cbs_init(&ctx, codecs[row[0]], NULL) < 0) return 1;
        ctx->trace_enable = 1;
        ctx->trace_read_callback = on_read;
        ctx->trace_write_callback = on_write;
        GetBitContext gb;
        PutBitContext pb;
        if (init_get_bits(&gb, in, bits) < 0) return 1;
        init_put_bits(&pb, out, cap);
        SEIRawMessage m = { .payload_type = type, .payload_size = declared };
        SEIRawMessageList list = {0};
        printf("case %d %u %u %u %u %u %u\n", row[0], row[1], type, bits, cap, declared, size);
        if (row[1] & 4) av_max_alloc(16);
        int r = is_list ? ff_cbs_sei_read_message_list(ctx, &gb, &list, 1)
                        : ff_cbs_sei_read_message(ctx, &gb, &m);
        av_max_alloc(SIZE_MAX);
        printf("read %d %d %d %u %zu\n", r, get_bits_count(&gb), list.nb_messages,
               m.payload_size, m.extension_bit_length);
        if (r == 0) {
            if (is_list)
                for (int i = 0; i < list.nb_messages; ++i) inspect(&list.messages[i], mutate);
            else inspect(&m, mutate);
            int w = is_list ? ff_cbs_sei_write_message_list(ctx, &pb, &list, 1)
                            : ff_cbs_sei_write_message(ctx, &pb, &m);
            int n = put_bits_count(&pb);
            printf("write %d %d %d %u\n", w, n, ctx->trace_enable, m.payload_size);
            flush_put_bits(&pb);
            fwrite(out, 1, (n + 7) / 8, stdout);
        }
        ff_cbs_sei_free_message_list(&list);
        av_refstruct_unref(&m.payload_ref);
        av_refstruct_unref(&m.extension_data);
        ff_cbs_close(&ctx);
        av_free(in);
        av_free(out);
    }
    return ferror(stdin) || ferror(stdout);
}
