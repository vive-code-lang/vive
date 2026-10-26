/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavcodec/bsf.h"
#include "libavcodec/codec_id.h"
#include "libavcodec/packet.h"
#include "libavutil/buffer.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#ifdef CHECK_DIRECT_BOUNDS
#include "bsf_vive.h"
static void bounds(void)
{
    const uint8_t packet[] = {0, 0x72, 0}, extra[] = {0, 1};
    uint8_t dst[] = {0xc7, 0xc7, 0xc7, 0xc7, 0xc7};
    uint64_t written = 0x1975;
    assert(!vive_bsf_prefix(packet, 3, 2, 2, extra, 2, 0, 2, 1, 0, &written));
    assert(!vive_bsf_prefix(packet, 3, 0, 3, extra, 2, 1, 2, 1, 0, &written));
    assert(written == 0x1975);
    assert(!vive_bsf_prepend(extra, 2, packet, 3, dst, 4, &written));
    assert(written == 0x1975 && !memcmp(dst, "\xc7\xc7\xc7\xc7\xc7", 5));
    assert(vive_bsf_prefix(packet, 3, 0, 3, extra, 2, 0, 2, 0, 0, &written) && !written);
    assert(vive_bsf_prefix(packet, 3, 0, 3, extra, 2, 0, 2, 0, 1, &written) && written == 2);
    assert(vive_bsf_prepend(extra, 2, packet, 3, dst, 5, &written));
    assert(written == 5 && !memcmp(dst, "\0\1\0\x72\0", 5));
    assert(vive_bsf_chomp(NULL, 0, &written) && !written);
}
#endif

static const uint8_t prefix[] = {0, 0, 1, 0xb0, 0x12};

static AVBSFContext *open_filter(const char *name, int all)
{
    AVBSFContext *ctx;
    assert(av_bsf_alloc(av_bsf_get_by_name(name), &ctx) == 0);
    ctx->par_in->codec_id = AV_CODEC_ID_MPEG4;
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->time_base_in = (AVRational){1, 90000};
    ctx->par_in->extradata = av_mallocz(sizeof(prefix) + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(ctx->par_in->extradata);
    memcpy(ctx->par_in->extradata, prefix, sizeof(prefix));
    ctx->par_in->extradata_size = sizeof(prefix);
    if (!strcmp(name, "dump_extra"))
        assert(av_opt_set(ctx->priv_data, "freq", all ? "all" : "keyframe", 0) == 0);
    assert(av_bsf_init(ctx) == 0);
    return ctx;
}

static int run(const char *name, int all)
{
    AVBSFContext *ctx = open_filter(name, all);
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc(), *next = av_packet_alloc();
    int cases = 0;
    assert(in && out && next && av_new_packet(next, 1) == 0);
    for (int size = 0; size <= 16; size++) {
        for (int tail = 0; tail <= size; tail++) {
            for (int duplicate = 0; duplicate < 2; duplicate++) {
                for (int key = 0; key < 2; key++) {
                    uint8_t original[16];
                    assert(av_new_packet(in, size + 1) == 0);
                    /* Exercise packet data at a nonzero offset in its AVBuffer. */
                    ++in->data;
                    --in->size;
                    for (int i = 0; i < size; i++)
                        in->data[i] = i < size - tail ? (uint8_t)(13 + 7*i) : 0;
                    if (duplicate && size >= (int)sizeof(prefix))
                        memcpy(in->data, prefix, sizeof(prefix));
                    memcpy(original, in->data, size);
                    uint8_t *side = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 3);
                    assert(side);
                    memcpy(side, "k\0v", 3);
                    in->pts = 9000 + cases;
                    in->dts = cases - 17;
                    in->duration = 17;
                    in->pos = cases + 80000;
                    in->stream_index = 2;
                    in->flags = (key ? AV_PKT_FLAG_KEY : 0) | AV_PKT_FLAG_DISCARD;
                    in->opaque_ref = av_buffer_alloc(1);
                    assert(in->opaque_ref);
                    *in->opaque_ref->data = (uint8_t)cases;
                    AVBufferRef *held = av_buffer_ref(in->buf);
                    uint8_t *address = in->data;
                    assert(held && av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
                    assert(av_bsf_send_packet(ctx, in) == 0 && !in->buf);
                    assert(av_bsf_send_packet(ctx, next) == AVERROR(EAGAIN) && next->buf);
                    assert(av_bsf_receive_packet(ctx, out) == 0);
                    int bytes = size, add = 0;
                    if (!strcmp(name, "chomp")) {
                        while (bytes && original[bytes-1] == 0) --bytes;
                    } else if ((all || key) &&
                               (size < (int)sizeof(prefix) || memcmp(original, prefix, sizeof(prefix)))) {
                        add = sizeof(prefix);
                    }
                    assert(out->size == bytes + add && (out->data == address) == (add == 0));
                    if (add) assert(!memcmp(out->data, prefix, add));
                    assert(!memcmp(out->data + add, original, bytes));
                    assert(out->pts == 9000 + cases && out->dts == cases - 17 && out->duration == 17);
                    assert(out->pos == cases + 80000 && out->flags == ((key ? AV_PKT_FLAG_KEY : 0) | AV_PKT_FLAG_DISCARD));
                    assert(out->stream_index == 2 && out->side_data_elems == 1 && out->side_data[0].size == 3);
                    assert(!memcmp(out->side_data[0].data, "k\0v", 3) && *out->opaque_ref->data == (uint8_t)cases);
                    assert(!memcmp(address, original, size));
                    av_buffer_unref(&held);
                    av_packet_unref(out);
                    cases++;
                }
            }
        }
    }
    assert(av_bsf_send_packet(ctx, NULL) == 0 && av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
    assert(av_bsf_send_packet(ctx, next) == AVERROR(EINVAL) && next->buf);
    av_bsf_flush(ctx);
    assert(av_bsf_send_packet(ctx, next) == 0 && av_bsf_receive_packet(ctx, out) == 0);
    av_packet_free(&in);
    av_packet_free(&out);
    av_packet_free(&next);
    av_bsf_free(&ctx);
    return cases;
}

static int refuse(const char *name, int expected, int limit_allocation)
{
    AVBSFContext *ctx = open_filter(name, 1);
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    assert(in && out && av_new_packet(in, 128) == 0);
    memset(in->data, 0x5a, in->size);
    AVBufferRef *held = av_buffer_ref(in->buf);
    assert(held && av_bsf_send_packet(ctx, in) == 0);
    if (limit_allocation) av_max_alloc(1);
    int ret = av_bsf_receive_packet(ctx, out);
    if (limit_allocation) av_max_alloc(INT_MAX);
    assert(ret == expected && !out->buf && !in->buf);
    assert(av_buffer_get_ref_count(held) == 1 && held->data[0] == 0x5a);
    av_buffer_unref(&held);
    av_packet_free(&in);
    av_packet_free(&out);
    av_bsf_free(&ctx);
    return ret;
}

static void count_free(void *opaque, uint8_t *data)
{
    ++*(int *)opaque;
    av_free(data);
}

static AVBufferRef *counted(size_t size, int *releases)
{
    uint8_t *data = av_mallocz(size);
    assert(data);
    AVBufferRef *ref = av_buffer_create(data, size, count_free, releases, 0);
    assert(ref);
    return ref;
}

static void custody(const char *path)
{
    int chomp = !strncmp(path, "chomp", 5), duplicate = !strcmp(path, "duplicate");
    int nonkey = !strcmp(path, "nonkey"), rewrite = !strcmp(path, "rewrite");
    int alloc = !strcmp(path, "allocate"), props = !strcmp(path, "props");
    int err = alloc || props ? AVERROR(ENOMEM) : !strcmp(path, "prefix") ? AVERROR(ERANGE) :
              !strcmp(path, "fill") || !strcmp(path, "chomp-refusal") ? AVERROR_INVALIDDATA : 0;
    AVBSFContext *ctx = open_filter(chomp ? "chomp" : "dump_extra", !nonkey);
    AVPacket *in = av_packet_alloc(), *out = av_packet_alloc();
    int data_frees = 0, opaque_frees = 0;
    assert(in && out);
    in->buf = counted(16 + AV_INPUT_BUFFER_PADDING_SIZE, &data_frees);
    in->data = in->buf->data + 3;
    in->size = 12;
    memset(in->data, 0x35, 9);
    if (duplicate) memcpy(in->data, prefix, sizeof(prefix));
    in->flags = nonkey ? 0 : AV_PKT_FLAG_KEY;
    in->pts = 513;
    in->opaque_ref = counted(1, &opaque_frees);
    uint8_t *side = av_packet_new_side_data(in, AV_PKT_DATA_STRINGS_METADATA, 4096);
    assert(side);
    memset(side, 0x59, 4096);
    AVBufferRef *held = av_buffer_ref(in->buf), *opaque = av_buffer_ref(in->opaque_ref);
    uint8_t *original = in->data;
    assert(held && opaque && av_bsf_send_packet(ctx, in) == 0 && !in->buf);

    /* The destination needs <512 bytes. Its 4096-byte side data copy cannot fit that limit. */
    if (alloc || duplicate || nonkey) av_max_alloc(1);
    if (props) av_max_alloc(512);
    int rc = av_bsf_receive_packet(ctx, out);
    av_max_alloc(INT_MAX);
    assert(rc == err && !data_frees && !opaque_frees);
    int bytes = out->size, reused = out->buf && out->data == original;
    if (err) {
        assert(!out->buf && !out->side_data && !out->opaque_ref);
    } else {
        int expected = rewrite ? 12 + sizeof(prefix) : chomp ? 9 : 12;
        assert(out->size == expected && out->pts == 513);
        assert((out->data == original) == !rewrite);
        assert(out->side_data_elems == 1 && out->side_data[0].size == 4096);
        assert((out->side_data[0].data == side) == !rewrite && out->side_data[0].data[4095] == 0x59);
        assert(out->opaque_ref->data == opaque->data);
        if (rewrite) assert(!memcmp(out->data, prefix, sizeof(prefix)) && !memcmp(out->data + sizeof(prefix), original, 12));
    }
    assert(av_buffer_get_ref_count(held) == (err || rewrite ? 1 : 2));
    assert(av_buffer_get_ref_count(opaque) == (err ? 1 : 2));
    av_packet_unref(out);
    assert(av_buffer_get_ref_count(held) == 1 && av_buffer_get_ref_count(opaque) == 1);
    av_buffer_unref(&held);
    av_buffer_unref(&opaque);
    assert(data_frees == 1 && opaque_frees == 1);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    assert(av_bsf_send_packet(ctx, NULL) == 0 && av_bsf_receive_packet(ctx, out) == AVERROR_EOF);
    av_bsf_flush(ctx);
    assert(av_bsf_receive_packet(ctx, out) == AVERROR(EAGAIN));
    av_packet_free(&in);
    av_packet_free(&out);
    av_bsf_free(&ctx);
    printf("%s rc=%d bytes=%d reused=%d data_frees=%d opaque_frees=%d\n", path, rc, bytes, reused, data_frees, opaque_frees);
}

#ifdef CHECK_DIRECT_BOUNDS
struct Nested {
    AVBSFContext *ctx;
    AVPacket *output;
    int calls;
};

static void nested_free(void *opaque, uint8_t *data)
{
    struct Nested *nested = opaque;
    uint64_t status;
    /* The outer receive was already claimed. A separate real registration can nest here. */
    assert(vive_bsf_filter_dump(1, &status) && status == EINVAL);
    assert(av_bsf_receive_packet(nested->ctx, nested->output) == 0);
    assert(nested->output->size == 1 && nested->output->data[0] == 0x71);
    assert(vive_bsf_filter_dump(1, &status) && status == EINVAL);
    ++nested->calls;
    av_free(data);
}

static void nested_scope(void)
{
    struct Nested nested = { open_filter("chomp", 0), av_packet_alloc(), 0 };
    AVBSFContext *outer = open_filter("dump_extra", 1);
    AVPacket *pkt = av_packet_alloc();
    uint64_t status;
    assert(vive_bsf_filter_chomp(0, &status) && status == EINVAL);
    assert(vive_bsf_filter_dump(1, &status) && status == EINVAL);
    assert(nested.output && pkt && av_new_packet(pkt, 3) == 0);
    memcpy(pkt->data, "\x71\0", 3);
    assert(av_bsf_send_packet(nested.ctx, pkt) == 0);
    uint8_t *data = av_mallocz(1 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(data);
    data[0] = 0x35;
    pkt->buf = av_buffer_create(data, 1 + AV_INPUT_BUFFER_PADDING_SIZE, nested_free, &nested, 0);
    assert(pkt->buf);
    pkt->data = data;
    pkt->size = 1;
    assert(av_bsf_send_packet(outer, pkt) == 0 && av_bsf_receive_packet(outer, pkt) == 0);
    assert(nested.calls == 1 && pkt->size == sizeof(prefix) + 1 && pkt->data[sizeof(prefix)] == 0x35);
    av_packet_free(&pkt);
    av_packet_free(&nested.output);
    av_bsf_free(&nested.ctx);
    av_bsf_free(&outer);
}
#endif

int main(int argc, char **argv)
{
#if defined(CHECK_DIRECT_BOUNDS) && !defined(REFUSE_CHOMP) && !defined(REFUSE_PREFIX) && !defined(REFUSE_PREPEND)
    bounds();
    nested_scope();
#endif
    if (argc == 2) {
        if (!strncmp(argv[1], "own-", 4)) {
            custody(argv[1] + 4);
            return 0;
        }
        int prefix = !strcmp(argv[1], "prefix");
        int ret = refuse(!strcmp(argv[1], "chomp") ? "chomp" : "dump_extra",
                         prefix ? AVERROR(ERANGE) : AVERROR_INVALIDDATA, 0);
        printf("refused=%d\n", ret);
        return 0;
    }
    printf("chomp=%d dump_key=%d dump_all=%d\n", run("chomp", 0), run("dump_extra", 0), run("dump_extra", 1));
    printf("allocation=%d\n", refuse("dump_extra", AVERROR(ENOMEM), 1));
    return 0;
}
