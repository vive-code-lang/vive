/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/cbs.h"
#include "libavcodec/cbs_av1.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/put_bits.h"
#include "libavformat/avformat.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include <stdio.h>

/* The public CBS writer normally chooses a growing internal buffer. Calling
 * its registered writer lets us observe precisely the boundary before retry. */
static void write_case(FILE *record, int kind, unsigned size, int fixed, int capacity)
{
    CodedBitstreamContext *ctx = NULL;
    av_assert0(ff_cbs_init(&ctx, AV_CODEC_ID_AV1, NULL) == 0);
    CodedBitstreamAV1Context *p = ctx->priv_data;
    AV1RawOBU raw = { .header.obu_type = kind };
    CodedBitstreamUnit unit = { .type = kind, .content = &raw };
    uint8_t data[130], buffer[320];
    for (unsigned i = 0; i < sizeof(data); i++)
        data[i] = 13 + 17 * i;
    if (kind == AV1_OBU_TILE_GROUP) {
        raw.obu.tile_group.tile_data = (AV1RawTileData){ .data = data, .data_size = size };
    } else if (kind == AV1_OBU_TILE_LIST) {
        raw.obu.tile_list.tile_count_minus_1 = 3;
        raw.obu.tile_list.tile_data = (AV1RawTileData){ .data = data, .data_size = size };
    } else if (kind == AV1_OBU_METADATA) {
        raw.obu.metadata.metadata_type = AV1_METADATA_TYPE_HDR_CLL;
        raw.obu.metadata.metadata.hdr_cll = (AV1RawMetadataHDRCLL){ 131, 61 };
    } else if (kind == AV1_OBU_PADDING) {
        raw.obu.padding.payload = data;
        raw.obu.padding.payload_size = size;
    }
    p->tile_cols = 2;
    p->tile_rows = 1;
    p->seen_frame_header = 1;
    p->fixed_obu_size_length = fixed;
    p->sequence_header_ref = av_refstruct_allocz(sizeof(*p->sequence_header_ref));
    av_assert0(p->sequence_header_ref);
    p->sequence_header = &p->sequence_header_ref->obu.sequence_header;
    p->frame_header_ref = av_buffer_alloc(1);
    av_assert0(p->frame_header_ref);
    void *sequence = p->sequence_header_ref;
    AVBuffer *frame = p->frame_header_ref->buffer;

    for (int attempt = 0; attempt < 2; attempt++) {
        PutBitContext bits;
        memset(buffer, 0xa5, sizeof(buffer));
        init_put_bits(&bits, buffer, attempt ? sizeof(buffer) : capacity);
        put_bits(&bits, 8, 0x7e);
        int rc = ctx->codec->write_unit(ctx, &unit, &bits);
        int count = put_bits_count(&bits);
        av_assert0(p->sequence_header_ref == sequence && p->frame_header_ref->buffer == frame);
        av_assert0(av_buffer_get_ref_count(p->frame_header_ref) == 1);
        int state[] = { rc, count, raw.header.obu_has_size_field, (int)raw.obu_size,
                        p->tile_num, p->seen_frame_header };
        av_assert0(fwrite(state, sizeof(state), 1, record) == 1);
        av_assert0(fwrite(buffer, sizeof(buffer), 1, record) == 1);
        if (kind == AV1_OBU_TILE_GROUP && rc == AVERROR(ENOSPC))
            av_assert0(p->tile_num == 0 && p->seen_frame_header == 1);
        if (rc != AVERROR(ENOSPC))
            break;
    }
    ff_cbs_close(&ctx);
}

/* Exercise the actual writer's 1 MiB retry, the fragment's zero padding and
 * the separately valid case of a fragment containing no units. */
static void assemble(FILE *record)
{
    CodedBitstreamContext *ctx = NULL;
    av_assert0(!ff_cbs_init(&ctx, AV_CODEC_ID_AV1, NULL));
    AV1RawOBU *list = av_refstruct_allocz(sizeof(*list));
    AV1RawOBU *delimiter = av_refstruct_allocz(sizeof(*delimiter));
    av_assert0(list && delimiter);
    CodedBitstreamFragment fragment = { 0 };
    AVBufferRef *tile = av_buffer_alloc(1024 * 1024 + 21);
    av_assert0(tile);
    for (size_t i = 0; i < tile->size; i++)
        tile->data[i] = (uint8_t)(i * 3 + (i >> 7));
    delimiter->header.obu_type = AV1_OBU_TEMPORAL_DELIMITER;
    list->header.obu_type = AV1_OBU_TILE_LIST;
    list->obu.tile_list.tile_data = (AV1RawTileData){ .data = tile->data, .data_size = tile->size };
    av_assert0(!ff_cbs_insert_unit_content(&fragment, -1, AV1_OBU_TEMPORAL_DELIMITER, delimiter, delimiter));
    av_assert0(!ff_cbs_insert_unit_content(&fragment, -1, AV1_OBU_TILE_LIST, list, list));
    av_assert0(!ff_cbs_write_fragment_data(ctx, &fragment));
    av_assert0(ctx->write_buffer_size > tile->size);
    av_assert0(!memcmp(fragment.data + fragment.data_size - tile->size, tile->data, tile->size));
    for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++)
        av_assert0(fragment.data[fragment.data_size + i] == 0);
    av_assert0(fwrite(fragment.data, fragment.data_size + AV_INPUT_BUFFER_PADDING_SIZE, 1, record) == 1);
    ff_cbs_fragment_free(&fragment);
    av_refstruct_unref(&list);
    av_refstruct_unref(&delimiter);
    av_buffer_unref(&tile);

    av_assert0(!ctx->codec->assemble_fragment(ctx, &fragment));
    av_assert0(fragment.data_size == 0 && fragment.data != NULL);
    av_assert0(fwrite(fragment.data, AV_INPUT_BUFFER_PADDING_SIZE, 1, record) == 1);
    ff_cbs_fragment_free(&fragment);
    ff_cbs_close(&ctx);
}

static void allocation_failure(void)
{
    CodedBitstreamContext *ctx = NULL;
    av_assert0(!ff_cbs_init(&ctx, AV_CODEC_ID_AV1, NULL));
    CodedBitstreamAV1Context *p = ctx->priv_data;
    AV1RawOBU delimiter = { .header.obu_type = AV1_OBU_TEMPORAL_DELIMITER };
    CodedBitstreamUnit unit = { .type = AV1_OBU_TEMPORAL_DELIMITER, .content = &delimiter };
    CodedBitstreamFragment fragment = { 0 };
    uint8_t bytes[32];
    PutBitContext bits;
    init_put_bits(&bits, bytes, sizeof(bytes));
    p->seen_frame_header = 1;
    p->frame_header_ref = av_buffer_alloc(1);
    av_assert0(p->frame_header_ref);

    av_max_alloc(1);
    int save = ctx->codec->write_unit(ctx, &unit, &bits);
    int alloc = ctx->codec->assemble_fragment(ctx, &fragment);
    av_max_alloc(SIZE_MAX);
    av_assert0(save == AVERROR(ENOMEM) && !put_bits_count(&bits));
    av_assert0(p->seen_frame_header && av_buffer_get_ref_count(p->frame_header_ref) == 1);
    av_assert0(alloc == AVERROR(ENOMEM) && !fragment.data_ref);
    ff_cbs_close(&ctx);
}

static void write_fragment(CodedBitstreamContext *writer, CodedBitstreamFragment *frag)
{
    av_assert0(!ff_cbs_write_fragment_data(writer, frag));
    uint64_t size = frag->data_size;
    av_assert0(fwrite(&size, sizeof(size), 1, stdout) == 1);
    av_assert0(fwrite(frag->data, 1, size, stdout) == size);
    ff_cbs_fragment_reset(frag);
}

static void rewrite_media(const char *path)
{
    CodedBitstreamContext *reader = NULL, *writer = NULL;
    CodedBitstreamFragment frag = { 0 };
    AVFormatContext *input = NULL;
    av_assert0(!avformat_open_input(&input, path, NULL, NULL));
    av_assert0(avformat_find_stream_info(input, NULL) >= 0);
    int video = av_find_best_stream(input, AVMEDIA_TYPE_VIDEO, -1, -1, NULL, 0);
    av_assert0(video >= 0);
    AVCodecParameters *par = input->streams[video]->codecpar;
    av_assert0(!ff_cbs_init(&reader, AV_CODEC_ID_AV1, NULL));
    av_assert0(!ff_cbs_init(&writer, AV_CODEC_ID_AV1, NULL));
    if (par->extradata_size) {
        av_assert0(!ff_cbs_read_extradata(reader, &frag, par));
        write_fragment(writer, &frag);
    }
    AVPacket *pkt = av_packet_alloc();
    av_assert0(pkt);
    while (av_read_frame(input, pkt) == 0) {
        if (pkt->stream_index == video) {
            av_assert0(!ff_cbs_read_packet(reader, &frag, pkt));
            write_fragment(writer, &frag);
        }
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    ff_cbs_fragment_free(&frag);
    ff_cbs_close(&reader);
    ff_cbs_close(&writer);
    avformat_close_input(&input);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 3 && !strcmp(argv[1], "--media")) {
        rewrite_media(argv[2]);
        return 0;
    }
    FILE *record = argc == 2 ? fopen(argv[1], "wb") : stdout;
    av_assert0(record);
    const int kinds[] = { AV1_OBU_TEMPORAL_DELIMITER, AV1_OBU_TILE_GROUP, AV1_OBU_TILE_LIST,
                          AV1_OBU_METADATA, AV1_OBU_PADDING, 9 };
    const unsigned sizes[] = { 0, 1, 7, 126, 127, 128, 130 };
    const int lengths[] = { 0, 1, 2, 8 }, capacities[] = { 16, 24, 128, 144, 320 };
    for (unsigned k = 0; k < sizeof(kinds) / sizeof(*kinds); k++)
        for (unsigned s = 0; s < sizeof(sizes) / sizeof(*sizes); s++)
            for (unsigned l = 0; l < sizeof(lengths) / sizeof(*lengths); l++)
                for (unsigned c = 0; c < sizeof(capacities) / sizeof(*capacities); c++)
                    write_case(record, kinds[k], sizes[s], lengths[l], capacities[c]);
    assemble(record);
    allocation_failure();
    av_assert0(!fclose(record));
    return 0;
}
