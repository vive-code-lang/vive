/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdio.h>
#include "libavcodec/cbs_av1.c"

static uint32_t seed = 934127;
static uint32_t word(void)
{
    seed = 1103515245 * seed + 12345;
    return seed ^ (seed >> 13);
}

static void trace_read(void *unused, GetBitContext *gb, int n, const char *name, const int *sub, int64_t value)
{
    printf(" r %d %d %s %d %"PRId64"\n", get_bits_count(gb), n, name, sub ? sub[1] : -1, value);
}

static void trace_write(void *unused, PutBitContext *pb, int n, const char *name, const int *sub, int64_t value)
{
    printf(" w %d %d %s %d %"PRId64"\n", put_bits_count(pb), n, name, sub ? sub[1] : -1, value);
}

static void sample(CodedBitstreamContext *ctx, int kind, unsigned i)
{
    uint8_t src[16+AV_INPUT_BUFFER_PADDING_SIZE] = {0}, dst[16+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    GetBitContext gb;
    PutBitContext pb;
    for (int k = 0; k < 16; ++k) src[k] = i % 9 ? word() : (i & 1) ? 0xff : 0;
    int prefix = i % 8, bytes = 1+i%11, subs[] = {1, (int)i%8};
    init_get_bits(&gb, src, prefix+(i/8)%73);
    skip_bits(&gb, prefix);
    init_put_bits(&pb, dst, bytes);
    if (prefix) put_bits(&pb, prefix, (1u << prefix)-1);
    uint64_t wide = 0x76543210;
    uint32_t read = wide, value = word(), max = 1+i%257;
    int a, b;
    switch (kind) {
    case 0: {
        unsigned lo = i%5, hi = i%2 ? UINT32_MAX-1 : 23;
        a = cbs_av1_read_uvlc(ctx, &gb, "value", &read, lo, hi);
        b = cbs_av1_write_uvlc(ctx, &pb, "value", value >> (i%27), lo, hi);
        break;
    }
    case 1:
        a = cbs_av1_read_leb128(ctx, &gb, "value", &wide);
        b = cbs_av1_write_leb128(ctx, &pb, "value", value >> (i%32), i%9);
        break;
    case 2:
        a = cbs_av1_read_ns(ctx, &gb, max, "value", subs, &read);
        b = cbs_av1_write_ns(ctx, &pb, max, "value", subs, i%7 ? value%max : max+1);
        break;
    case 3:
        a = cbs_av1_read_increment(ctx, &gb, 17, 17+i%32, "value", &read);
        b = cbs_av1_write_increment(ctx, &pb, 17, 17+i%32, "value", 17+value%33);
        break;
    default:
        a = cbs_av1_read_subexp(ctx, &gb, 8193, "value", subs, &read);
        b = cbs_av1_write_subexp(ctx, &pb, 8193, "value", subs, value%8196);
        break;
    }
    int at = put_bits_count(&pb);
    flush_put_bits(&pb);
    printf("%d %u %d %d %d %d %"PRIu64" ", kind, i, a, b, get_bits_count(&gb), at, kind == 1 ? wide : read);
    for (int k = 0; k < bytes; ++k) printf("%02x",dst[k]);
    putchar('\n');
}

static int split_history(CodedBitstreamContext *ctx, unsigned n)
{
    CodedBitstreamFragment frag = {0};
    unsigned cut = n % 48, config = n & 1;
    frag.data_ref = av_buffer_allocz(64+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!frag.data_ref) return 1;
    frag.data = frag.data_ref->data;
    frag.data_size = cut;
    uint8_t *p = frag.data;
    if (config) { p[0] = n % 7 ? 0x81 : 0x87; p += 4; }
    const uint8_t types[] = {2, 15, 1, 4, 5, 6, 7, 8, 3, 14};
    while (p < frag.data + 48) {
        uint8_t kind = types[word() % FF_ARRAY_ELEMS(types)];
        int ext = word() & 1, has = n % 13 != 0, size = word() % 5;
        *p++ = kind << 3 | ext << 2 | has << 1;
        if (ext) *p++ = word() & 0xf8;
        if (has) *p++ = size + (n%11==0 ? 80 : 0);
        for (int i = 0; i < size; ++i) *p++ = word();
    }
    if (n == 0) frag.data_size = (size_t)(INT_MAX/8)+1;
    int ret = cbs_av1_split_fragment(ctx, &frag, config);
    printf("split %u %d %d %d\n", n, ret, frag.nb_units, ctx->trace_enable);
    for (int i = 0; i < frag.nb_units; ++i) {
        CodedBitstreamUnit *u = &frag.units[i];
        ret = cbs_av1_read_unit(ctx, u);
        const AV1RawOBU *o = u->content;
        printf("unit %d %d %zu %zu %d %d %d %zu\n", ret, u->type, (size_t)(u->data-frag.data), u->data_size,
               !!o, o ? o->header.temporal_id : 0, o ? o->header.spatial_id : 0, o ? o->obu_size : 0);
    }
    ff_cbs_fragment_free(&frag);
    return 0;
}

int main(void)
{
    CodedBitstreamContext ctx = {.trace_enable = 1, .trace_read_callback = trace_read, .trace_write_callback = trace_write};
    av_log_set_level(AV_LOG_QUIET);
    for (int k = 0; k < 5; ++k) for (int i = 0; i < 4096; ++i) sample(&ctx, k, i);
    CodedBitstreamContext *active = NULL;
    if (ff_cbs_init(&active, AV_CODEC_ID_AV1, NULL) < 0) return 1;
    for (unsigned i = 0; i < 4096; ++i) {
        if (split_history(active, i)) return 1;
        if (i % 7 == 0) ff_cbs_flush(active);
    }
    ff_cbs_close(&active);
    return ferror(stdout) != 0;
}
