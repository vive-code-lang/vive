/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_h264.h"
#include "libavcodec/cbs_h265.h"
#include "libavcodec/cbs_h266.h"
#include "libavcodec/cbs_sei.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

#define CHECK(call) do { int err = (call); if (err < 0) { \
    fprintf(stderr, "%s returned %d at line %d\n", #call, err, __LINE__); exit(1); } } while (0)

static const enum AVCodecID ids[] = { AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_VVC };
static const unsigned leading[] = { H264_NAL_SEI, HEVC_NAL_SEI_PREFIX, VVC_PREFIX_SEI_NUT };
static const unsigned trailing[] = { H264_NAL_SEI, HEVC_NAL_SEI_SUFFIX, VVC_SUFFIX_SEI_NUT };
static const unsigned last_vcl[] = { H264_NAL_IDR_SLICE, HEVC_NAL_RSV_VCL31, VVC_RSV_IRAP_11 };
static const unsigned parameter[] = { H264_NAL_SPS, HEVC_NAL_SPS, VVC_SPS_NUT };

static SEIRawMessageList *list_at(CodedBitstreamFragment *f, int i, int family)
{
    void *content = f->units[i].content;
    switch (family) {
    case 0: return &((H264RawSEI *)content)->message_list;
    case 1: return &((H265RawSEI *)content)->message_list;
    default: return &((H266RawSEI *)content)->message_list;
    }
}

static void finalized(AVRefStructOpaque opaque, void *ignored)
{
    ++*(int *)opaque.nc;
}

static void describe(const CodedBitstreamFragment *f)
{
    for (int i = 0; i < f->nb_units; ++i)
        printf(" %u/%d", f->units[i].type, !!f->units[i].content);
    putchar('\n');
}

static void schema(CodedBitstreamContext *ctx, int family)
{
    for (int type = -1; type <= 320; ++type) {
        const SEIMessageTypeDescriptor *d = ff_cbs_sei_find_type(ctx, type);
        if (!d)
            continue;
        printf("descriptor %d %u %u %u %zu\n", type, d->prefix, d->suffix, !!d->write && !!d->read, d->size);
        SEIRawMessage m = { 0 };
        av_max_alloc(1);
        int err = ff_cbs_sei_alloc_message_payload(&m, d);
        av_max_alloc(INT_MAX);
        printf(" payload %d %u %d", err, m.payload_type, !!m.payload);
        CHECK(ff_cbs_sei_alloc_message_payload(&m, d));
        int count = 0;
        if (type == 4)
            ((SEIRawUserDataRegistered *)m.payload)->data_ref = av_refstruct_alloc_ext(1, 0, &count, finalized);
        if (type == 5)
            ((SEIRawUserDataUnregistered *)m.payload)->data_ref = av_refstruct_alloc_ext(1, 0, &count, finalized);
        av_refstruct_unref(&m.payload_ref);
        printf(" finalized %d\n", count);
    }
    CodedBitstreamFragment f = { 0 };
    for (int i = 0; i < 4; ++i) {
        int h = i % 2 ? trailing[family] : leading[family];
        CHECK(ff_cbs_insert_unit_content(&f, -1, h, NULL, NULL));
        CHECK(ff_cbs_alloc_unit_content(ctx, &f.units[i]));
        SEIRawMessageList *l = list_at(&f, i, family);
        for (int j = 0; j <= i; ++j) {
            CHECK(ff_cbs_sei_list_add(l));
            l->messages[j].payload_type = j % 2 ? 5 : 3;
            l->messages[j].payload_size = 10*i + j;
        }
    }
    for (int cycle = 0; cycle < 2; ++cycle) {
        for (int type = 3; type <= 6; ++type) {
            SEIRawMessage *it = NULL;
            int status;
            printf("find %d", type);
            while (!(status = ff_cbs_sei_find_message(ctx, &f, type, &it)))
                printf(" %u", it->payload_size);
            printf(" end %d\n", status);
        }
        ff_cbs_sei_delete_message_type(ctx, &f, 3);
    }
    ff_cbs_fragment_free(&f);
}

static void repairs(CodedBitstreamContext *ctx, int family, int corrected)
{
    CodedBitstreamFragment f = { 0 };
    SEIRawFillerPayload fill = { 0 };
    for (int prefix = 1; prefix >= (family ? 0 : 1); --prefix) {
        CHECK(ff_cbs_insert_unit_content(&f, -1, parameter[family], NULL, NULL));
        CHECK(ff_cbs_insert_unit_content(&f, -1, last_vcl[family], NULL, NULL));
        CHECK(ff_cbs_insert_unit_content(&f, -1, parameter[family], NULL, NULL));
        CHECK(ff_cbs_sei_add_message(ctx, &f, prefix, 3, &fill, NULL));
        printf("order %d %d", family, prefix);
        describe(&f);
        ff_cbs_fragment_reset(&f);
    }

    av_max_alloc(1);
    int err = ff_cbs_sei_add_message(ctx, &f, 1, 3, &fill, NULL);
    av_max_alloc(INT_MAX);
    printf("failed content %d rows %d\n", err, f.nb_units);
    ff_cbs_fragment_reset(&f);
    int finishes = 0;
    uint8_t *owned = av_refstruct_alloc_ext(1, 0, &finishes, finalized);
    CHECK(ff_cbs_sei_add_message(ctx, &f, 1, 3, &fill, NULL));
    CHECK(ff_cbs_sei_add_message(ctx, &f, 1, 5, owned, owned));
    SEIRawMessageList *l = list_at(&f, 0, family);
    l->messages[1].extension_data = av_refstruct_alloc_ext(1, 0, &finishes, finalized);
    l->messages[1].extension_bit_length = 7;
    l->messages[1].payload_size = 19;
    ff_cbs_sei_delete_message_type(ctx, &f, 3);
    CHECK(ff_cbs_sei_list_add(l));
    SEIRawMessage *slot = &l->messages[1];
    printf("reused row %d %d %d %zu %u\n", !!slot->payload, !!slot->payload_ref,
           !!slot->extension_data, slot->extension_bit_length, slot->payload_size);
    /* The pinned implementation leaves duplicate pointers outside the logical
     * row range after compaction. Remove those stale aliases before teardown. */
    *slot = (SEIRawMessage){ 0 };
    av_refstruct_unref(&owned);
    ff_cbs_fragment_reset(&f);
    printf("finalizers %d\n", finishes);

    CHECK(ff_cbs_sei_add_message(ctx, &f, 1, 3, &fill, NULL));
    ff_cbs_sei_delete_message_type(ctx, &f, 3);
    CHECK(ff_cbs_write_fragment_data(ctx, &f));
    CodedBitstreamFragment reparsed = { 0 };
    int reread = ff_cbs_read(ctx, &reparsed, f.data_ref, f.data, f.data_size);
    printf("last message %d units %zu wire %d reread\n", f.nb_units, f.data_size, reread);
    ff_cbs_fragment_free(&reparsed);
    ff_cbs_fragment_reset(&f);

    if (corrected) {
        AVBufferRef *buf = av_buffer_alloc(1);
        buf->data[0] = 0x80;
        CHECK(ff_cbs_append_unit_data(&f, leading[family], buf->data, 1, buf));
        av_buffer_unref(&buf);
        CHECK(ff_cbs_sei_add_message(ctx, &f, 1, 3, &fill, NULL));
        SEIRawMessage *it = NULL;
        CHECK(ff_cbs_sei_find_message(ctx, &f, 3, &it));
        ff_cbs_sei_delete_message_type(ctx, &f, 3);
        it = NULL;
        printf("opaque %d payload %02x rows", ff_cbs_sei_find_message(ctx, &f, 3, &it), f.units[0].data[0]);
        describe(&f);
    }
    ff_cbs_fragment_free(&f);
}

static void save_bytes(const char *name, const CodedBitstreamFragment *f)
{
    FILE *file = fopen(name, "wb");
    if (!file || fwrite(f->data, 1, f->data_size, file) != f->data_size || fclose(file))
        exit(1);
}

static void stream(int family, int prefix, const char *path, const char *added, const char *removed)
{
    CodedBitstreamContext *ctx = NULL, *verify = NULL;
    CodedBitstreamFragment f = { 0 }, check = { 0 };
    static uint8_t text[] = "Surface SEI round trip";
    SEIRawUserDataUnregistered u = { .uuid_iso_iec_11578 = { 0xf1, 0x39, 0x85, 0x44 },
                                     .data = text, .data_length = sizeof(text) };
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END)) exit(1);
    long size = ftell(file); rewind(file);
    uint8_t *bytes = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (fread(bytes, 1, size, file) != size || fclose(file)) exit(1);
    CHECK(ff_cbs_init(&ctx, ids[family], NULL));
    CHECK(ff_cbs_read(ctx, &f, NULL, bytes, size));
    CHECK(ff_cbs_sei_add_message(ctx, &f, prefix, SEI_TYPE_USER_DATA_UNREGISTERED, &u, NULL));
    CHECK(ff_cbs_write_fragment_data(ctx, &f));
    save_bytes(added, &f);
    CHECK(ff_cbs_init(&verify, ids[family], NULL));
    CHECK(ff_cbs_read(verify, &check, f.data_ref, f.data, f.data_size));
    SEIRawMessage *it = NULL;
    int seen = 0;
    while (!ff_cbs_sei_find_message(verify, &check, SEI_TYPE_USER_DATA_UNREGISTERED, &it)) {
        const SEIRawUserDataUnregistered *v = it->payload;
        if (!memcmp(v->uuid_iso_iec_11578, u.uuid_iso_iec_11578, 16) &&
            v->data_length == u.data_length && !memcmp(v->data, u.data, u.data_length))
            ++seen;
    }
    if (seen != 1) exit(2);
    ff_cbs_sei_delete_message_type(verify, &check, SEI_TYPE_USER_DATA_UNREGISTERED);
    it = NULL;
    if (ff_cbs_sei_find_message(verify, &check, SEI_TYPE_USER_DATA_UNREGISTERED, &it) != AVERROR(ENOENT)) exit(3);
    CHECK(ff_cbs_write_fragment_data(verify, &check));
    save_bytes(removed, &check);
    const size_t added_size = f.data_size;
    ff_cbs_fragment_reset(&f);
    ff_cbs_flush(ctx);
    CHECK(ff_cbs_read(ctx, &f, check.data_ref, check.data, check.data_size));
    it = NULL;
    if (ff_cbs_sei_find_message(ctx, &f, SEI_TYPE_USER_DATA_UNREGISTERED, &it) != AVERROR(ENOENT)) exit(4);
    printf("round-trip %d/%d %zu %zu\n", family, prefix, added_size, check.data_size);
    ff_cbs_fragment_free(&check); ff_cbs_close(&verify);
    ff_cbs_fragment_free(&f); ff_cbs_close(&ctx); av_free(bytes);
}

int main(int argc, char **argv)
{
    if (argc < 2) return 1;
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "stream") && argc == 7) {
        stream(atoi(argv[2]), atoi(argv[3]), argv[4], argv[5], argv[6]);
        return 0;
    }
    for (int family = 0; family < 3; ++family) {
        CodedBitstreamContext *ctx = NULL;
        CHECK(ff_cbs_init(&ctx, ids[family], NULL));
        if (!strcmp(argv[1], "schema"))
            schema(ctx, family);
        else
            repairs(ctx, family, argc >= 3);
        ff_cbs_close(&ctx);
    }
    return 0;
}
