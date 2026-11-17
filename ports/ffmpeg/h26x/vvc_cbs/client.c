/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/cbs_h266.h"
#include "libavcodec/cbs_internal.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); exit(1); } } while (0)

static int refuse_data;
AVBufferRef *probe_slice_data_ref(const AVBufferRef *buf)
{
    if (refuse_data)
        return NULL;
    return av_buffer_ref(buf);
}

static int is_slice(unsigned type)
{
    return type <= VVC_RASL_NUT || (type >= VVC_IDR_W_RADL && type <= VVC_GDR_NUT);
}

static void state(CodedBitstreamH266Context *s)
{
    uint32_t vps = 0, sps = 0;
    uint64_t pps = 0;
    for (int i = 0; i < VVC_MAX_VPS_COUNT; i++)
        vps |= (unsigned)!!s->vps[i] << i;
    for (int i = 0; i < VVC_MAX_SPS_COUNT; i++)
        sps |= (unsigned)!!s->sps[i] << i;
    for (int i = 0; i < VVC_MAX_PPS_COUNT; i++)
        pps |= (uint64_t)!!s->pps[i] << i;
    printf("state %x %x %"PRIx64" %d\n", vps, sps, pps, !!s->ph_ref);
}

static int write_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, size_t room, int dump)
{
    uint8_t *buffer = av_mallocz(room + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext out;
    init_put_bits(&out, buffer, room);
    int err = ctx->codec->write_unit(ctx, unit, &out);
    int n = put_bits_count(&out);
    flush_put_bits(&out);
    printf("write %d %d\n", err, n);
    if (dump)
        fwrite(buffer, 1, (n + 7) / 8, stdout);
    av_free(buffer);
    return err;
}

static void picture_owner(CodedBitstreamContext *ctx, CodedBitstreamUnit *parsed, int fixed)
{
    CodedBitstreamH266Context *s = ctx->priv_data;
    H266RawPH *external = av_memdup(parsed->content, sizeof(*external));
    struct Backing { uint64_t prefix; H266RawPH ph; } *backing = av_refstruct_allocz(sizeof(*backing));
    backing->ph = *external;
    CodedBitstreamUnit nested = { .type = VVC_PH_NUT, .content = &backing->ph, .content_ref = backing };
    CHECK(write_unit(ctx, &nested, 65536, 1) == 0 && s->ph_ref == backing);
    CHECK(s->ph == &backing->ph.ph_picture_header);
    av_refstruct_unref(&nested.content_ref);
    CodedBitstreamUnit promoted = {.type = VVC_PH_NUT, .content = external};
    CHECK(write_unit(ctx, &promoted, 65536, 1) == 0 && promoted.content_ref);
    H266RawPH *owned = promoted.content_ref;
    CHECK(s->ph_ref == owned);
    CHECK((s->ph == &owned->ph_picture_header) == fixed);
    CHECK((s->ph == &external->ph_picture_header) != fixed);
    ff_cbs_flush(ctx);
    CHECK(!s->ph_ref && ((s->ph == NULL) == fixed));
    av_refstruct_unref(&promoted.content_ref);
    av_free(external);
}

static void replace_sps(CodedBitstreamContext *ctx, CodedBitstreamUnit *parsed)
{
    CodedBitstreamH266Context *s = ctx->priv_data;
    H266RawPPS *pps = parsed->content;
    int id = pps->pps_seq_parameter_set_id, slot = pps->pps_pic_parameter_set_id;
    int other = (slot + 1) % VVC_MAX_PPS_COUNT;
    CHECK(s->sps[id] && s->pps[slot] == pps && !s->pps[other]);
    H266RawPPS *unrelated = s->pps[other] = av_refstruct_allocz(sizeof(*unrelated));
    unrelated->pps_seq_parameter_set_id = (id + 1) % VVC_MAX_SPS_COUNT;
    CodedBitstreamUnit same = { .type = VVC_SPS_NUT, .content = s->sps[id],
                                .content_ref = av_refstruct_ref(s->sps[id]) };
    CHECK(write_unit(ctx, &same, 1048576, 1) == 0);
    CHECK(s->pps[slot] == pps && s->pps[other] == unrelated);
    H266RawSPS *external = av_memdup(same.content, sizeof(*external));
    external->nal_unit_header.nuh_temporal_id_plus1 =
        external->nal_unit_header.nuh_temporal_id_plus1 == 1 ? 2 : 1;
    CodedBitstreamUnit changed = { .type = VVC_SPS_NUT, .content = external };
    CHECK(write_unit(ctx, &changed, 1048576, 1) == 0);
    CHECK(!s->pps[slot] && s->pps[other] == unrelated && s->sps[id] == changed.content_ref);
    av_refstruct_unref(&same.content_ref);
    av_refstruct_unref(&changed.content_ref);
    av_free(external);
}

static void report_slice(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, int read_status)
{
    CodedBitstreamH266Context *s = ctx->priv_data;
    H266RawSlice *slice = unit->content;
    printf("slice %d %zu %zu %d %d %d %d %d %d %d\n",
           slice->header.sh_picture_header_in_slice_header_flag, slice->header_size,
           slice->data_size, slice->data_bit_start, !!slice->ph_ref, !!slice->pps,
           !!slice->sps, !!slice->data_ref, !!slice->data, slice->ph && slice->ph == s->ph);
    if (!read_status) {
        CHECK(slice->ph == s->ph && slice->sps && slice->pps);
        CHECK(slice->data_ref && slice->data == unit->data + slice->header_size);
        CHECK(slice->header_size + slice->data_size == unit->data_size);
    }
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *ctx = NULL;
    CodedBitstreamFragment f = {0};
    const char *mode = argv[1];
    int fixed = argc > 2 && atoi(argv[2]);
    int owner = !strcmp(mode, "owner"), psets = !strcmp(mode, "parameter");
    int fail = !strcmp(mode, "refuse"), found = 0, decoded = 0;
    CodedBitstreamUnitType none = 0;
    av_log_set_level(AV_LOG_QUIET);
    CHECK(ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) == 0);
    ctx->decompose_unit_types = &none;
    ctx->nb_decompose_unit_types = 0;
    uint8_t header[4];
    while (fread(header, 1, 4, stdin) == 4) {
        size_t n = (uint32_t)header[0] << 24 | (uint32_t)header[1] << 16 | header[2] << 8 | header[3];
        uint8_t *packet = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        CHECK(packet && fread(packet, 1, n, stdin) == n);
        int split = ff_cbs_read(ctx, &f, NULL, packet, n);
        av_free(packet);
        printf("packet %d %d\n", split, f.nb_units);
        for (int i = 0; !split && i < f.nb_units; i++) {
            CodedBitstreamUnit *u = &f.units[i];
            refuse_data = fail && is_slice(u->type);
            int err = ctx->codec->read_unit(ctx, u);
            refuse_data = 0;
            printf("read %u %zu %d %d\n", u->type, u->data_size, err, !!u->content_ref);
            if (is_slice(u->type) && u->content)
                report_slice(ctx, u, err);
            if (fail && err == AVERROR(ENOMEM)) {
                H266RawSlice *slice = u->content;
                CHECK(slice && !slice->data_ref && !slice->data && slice->sps && slice->pps);
                found++;
            }
            if (err < 0)
                continue;
            decoded++;
            if (owner && u->type == VVC_PH_NUT) {
                picture_owner(ctx, u, fixed);
                found++;
                break;
            }
            if (psets && u->type == VVC_PPS_NUT) {
                replace_sps(ctx, u);
                found++;
                break;
            }
            if (!strcmp(mode, "units"))
                write_unit(ctx, u, 4 * u->data_size + 4096, 1);
        }
        state(ctx->priv_data);
        ff_cbs_fragment_reset(&f);
        if ((owner || psets) && found)
            break;
    }
    if (owner || psets || fail)
        CHECK(found > 0);
    if (!strcmp(mode, "units"))
        CHECK(decoded > 0);
    ff_cbs_fragment_free(&f);
    ff_cbs_close(&ctx);
    return 0;
}
