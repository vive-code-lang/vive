/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/dovi_rpu.h"
#include "libavutil/crc.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static char messages[1024];
static void record_log(void *ctx, int level, const char *fmt, va_list args)
{
    size_t used = strlen(messages);
    vsnprintf(messages + used, sizeof(messages) - used, fmt, args);
}

static void field(const char *step, const char *name, const void *data, size_t size)
{
    printf("%s %s %zu\n", step, name, size);
    if (size)
        fwrite(data, 1, size, stdout);
}

static void reset(DOVIContext *s)
{
    ff_dovi_ctx_unref(s);
    s->cfg.dv_profile = 8;
    s->cfg.dv_md_compression = AV_DOVI_COMPRESSION_EXTENDED;
}

static void curves(AVDOVIDataMapping *map, int wide)
{
    map->num_x_partitions = map->num_y_partitions = 1;
    map->nlq_method_idc = AV_DOVI_NLQ_NONE;
    for (int c = 0; c < 3; c++) {
        AVDOVIReshapingCurve *curve = &map->curves[c];
        curve->num_pivots = wide ? 9 : 2;
        for (int i = 0; i < curve->num_pivots; i++)
            curve->pivots[i] = 73 * i + c;
        for (int i = 0; i + 1 < curve->num_pivots; i++) {
            curve->mapping_idc[i] = wide ? AV_DOVI_MAPPING_MMR : AV_DOVI_MAPPING_POLYNOMIAL;
            curve->poly_order[i] = 1;
            curve->poly_coef[i][1] = 8192;
            curve->mmr_order[i] = 3;
        }
    }
}

static AVDOVIMetadata *picture(void)
{
    AVDOVIMetadata *md = av_dovi_metadata_alloc(NULL);
    if (!md) exit(2);
    *av_dovi_get_header(md) = (AVDOVIRpuDataHeader){
        .rpu_type = 2, .rpu_format = 18, .vdr_rpu_profile = 1, .coef_log2_denom = 13,
        .bl_bit_depth = 10, .el_bit_depth = 10, .vdr_bit_depth = 12, .disable_residual_flag = 1,
    };
    *av_dovi_get_color(md) = ff_dovi_color_default;
    curves(av_dovi_get_mapping(md), 0);
    md->num_ext_blocks = 4;
    av_dovi_get_ext(md, 0)->level = 1;
    av_dovi_get_ext(md, 0)->l1.avg_pq = 128;
    av_dovi_get_ext(md, 1)->level = 6;
    av_dovi_get_ext(md, 1)->l6.max_cll = 400;
    av_dovi_get_ext(md, 2)->level = 10;
    av_dovi_get_ext(md, 2)->l10.target_max_pq = 3000;
    av_dovi_get_ext(md, 3)->level = 3;
    return md;
}

static void observe(const char *step, DOVIContext *s, AVDOVIMetadata *md, int flags, int fault, int expected)
{
    static uint8_t untouched;
    uint8_t *out = &untouched, *previous = s->rpu_buf;
    int size = -701;
    messages[0] = 0;
    if (fault) av_max_alloc(1);
    int status = ff_dovi_rpu_generate(s, md, flags, &out, &size);
    if (fault) av_max_alloc(INT_MAX);
    if (status != expected || (!status && md && (!out || out == &untouched || size < 5))) {
        fprintf(stderr, "%s status %d (expected %d), size %d\n", step, status, expected, size);
        exit(3);
    }
    int active = s->mapping ? -2 : -1;
    for (int i = 0; s->mapping && i <= DOVI_MAX_DM_ID; i++)
        if (s->mapping == s->vdr[i]) active = i;
    int kind = !out ? 0 : out == &untouched ? 1 : 2;
    int raw = !(flags & (FF_DOVI_WRAP_NAL | FF_DOVI_WRAP_T35));
    int32_t call[] = { status, size, kind, active, s->color == &ff_dovi_color_default ? 2 :
                       s->color && s->color == s->dm ? 1 : 0, !!s->rpu_buf, s->rpu_buf_sz,
                       !!s->dm, !!s->ext_blocks, raw && kind == 2 && out == previous };
    field(step, "call", call, sizeof(call));
    field(step, "log", messages, strlen(messages));
    field(step, "header", &s->header, sizeof(s->header));
    if (s->dm) field(step, "dm", s->dm, sizeof(*s->dm));
    if (s->ext_blocks) field(step, "extensions", s->ext_blocks, sizeof(*s->ext_blocks));
    for (int i = 0; i <= DOVI_MAX_DM_ID; i++) {
        if (s->vdr[i]) {
            char key[16];
            snprintf(key, sizeof(key), "vdr%d", i);
            field(step, key, s->vdr[i], sizeof(*s->vdr[i]));
        }
    }
    if (!status && kind == 2) {
        if (out == s->rpu_buf || (raw && (out[size - 1] != 0x80 ||
            av_crc(av_crc_get_table(AV_CRC_32_IEEE), -1, out, size - 1)))) {
            fprintf(stderr, "%s invalid raw CRC/terminator or shared output ownership\n", step);
            exit(4);
        }
        field(step, "rpu", out, size);
        av_free(out);
    }
}

static void histories(DOVIContext *s, AVDOVIMetadata *md)
{
    const int compressed = FF_DOVI_COMPRESS_RPU, nal = FF_DOVI_WRAP_NAL, t35 = FF_DOVI_WRAP_T35;
    AVDOVIDataMapping *map = av_dovi_get_mapping(md);
    AVDOVIColorMetadata *color = av_dovi_get_color(md);
    observe("absent", s, NULL, nal, 0, 0);
    observe("first", s, md, 0, 0, 0);
    observe("reuse", s, md, nal | compressed, 0, 0);
    FFSWAP(AVDOVIDmData, *av_dovi_get_ext(md, 1), *av_dovi_get_ext(md, 2));
    av_dovi_get_ext(md, 0)->l1.avg_pq++;
    observe("reordered-static", s, md, t35 | compressed, 0, 0);
    av_dovi_get_ext(md, 2)->l6.max_cll++;
    observe("changed-static", s, md, compressed, 0, 0);
    color->ycc_to_rgb_matrix[0].num *= 2;
    color->ycc_to_rgb_matrix[0].den *= 2;
    observe("equal-rational", s, md, nal | compressed, 0, 0);
    map->vdr_rpu_id = 5;
    observe("extended-new-id", s, md, t35 | compressed, 0, 0);
    observe("transfer-cache", s, md, compressed, 0, 0);
    s->cfg.dv_md_compression = AV_DOVI_COMPRESSION_LIMITED;
    observe("limited-nonzero-id", s, md, t35 | nal | compressed, 0, 0);
    map->vdr_rpu_id = 0;
    observe("limited-id-zero", s, md, nal | compressed, 0, 0);
    observe("limited-reuse", s, md, t35 | compressed, 0, 0);
    curves(map, 1);
    observe("long-emdf", s, md, t35, 0, 0);
    observe("nal-escape", s, md, nal, 0, 0);
    md->num_ext_blocks = 0;
    *color = ff_dovi_color_default;
    observe("drop-dynamic-metadata", s, md, 0, 0, 0);
}

static void faults(DOVIContext *s, AVDOVIMetadata *md)
{
    const int oom = AVERROR(ENOMEM);
    reset(s);
    s->cfg.dv_md_compression = AV_DOVI_COMPRESSION_RESERVED;
    observe("reserved", s, md, FF_DOVI_COMPRESS_RPU, 0, AVERROR(EINVAL));
    av_dovi_get_header(md)->rpu_type = 1;
    observe("bad-rpu", s, md, 0, 0, AVERROR_INVALIDDATA);
    av_dovi_get_header(md)->rpu_type = 2;
    observe("vdr-oom", s, md, 0, 1, oom);
    md->num_ext_blocks = 0;
    observe("seed-vdr", s, md, 0, 0, 0);
    md->num_ext_blocks = 4;
    observe("extensions-oom", s, md, 0, 1, oom);
    s->ext_blocks = av_refstruct_allocz(sizeof(*s->ext_blocks));
    observe("color-oom", s, md, 0, 1, oom);
    av_dovi_get_ext(md, 0)->level = 99;
    observe("unknown-extension", s, md, 0, 0, AVERROR_INVALIDDATA);
    av_dovi_get_ext(md, 0)->level = 1;
    observe("scratch-oom", s, md, 0, 1, oom);
    observe("seed-buffer", s, md, FF_DOVI_WRAP_NAL, 0, 0);
    observe("nal-oom", s, md, FF_DOVI_WRAP_NAL, 1, oom);
    observe("t35-oom", s, md, FF_DOVI_WRAP_T35, 1, oom);
    observe("recover", s, md, 0, 0, 0);
}

/* FFmpeg 8.1.1 dereferences absent color or extension history here. */
static void cold_compression(DOVIContext *s, AVDOVIMetadata *md)
{
    md->num_ext_blocks = 0;
    observe("cold-compressed", s, md, FF_DOVI_COMPRESS_RPU, 0, 0);
    av_dovi_get_color(md)->source_max_pq--;
    observe("seed-color-only", s, md, 0, 0, 0);
    observe("no-extension-history", s, md, FF_DOVI_COMPRESS_RPU, 0, 0);
}

int main(int argc, char **argv)
{
    DOVIContext state = {0};
    AVDOVIMetadata *md = picture();
    av_log_set_callback(record_log);
    reset(&state);
    if (argc > 1 && !strcmp(argv[1], "cold"))
        cold_compression(&state, md);
    else {
        histories(&state, md);
        av_free(md);
        md = picture();
        faults(&state, md);
    }
    ff_dovi_ctx_unref(&state);
    av_free(md);
    return ferror(stdout);
}
