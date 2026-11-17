/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_PPS_ADAPTER_H
#define VIVE_VVC_PPS_ADAPTER_H
#include <syntax_record.h>
#include <vive_vvc_cbs_pps.h>

typedef struct VPQJob {
    FFViveCBSSyntax io;
    uint16_t slice_ctu[2][VVC_MAX_SLICES];
} VPQJob;

#define VPQ_MEMBER0(n,t,m,l) [VPQ_##n] = FFV_CBS_MEMBER0(t,m,l),
#define VPQ_MEMBER1(n,t,m,l) [VPQ_##n] = FFV_CBS_MEMBER1(t,m,l),
#define VPQ_MEMBER2(n,t,m,l) [VPQ_##n] = FFV_CBS_MEMBER2(t,m,l),
static const FFViveCBSMember vpq_members[] = {
#include <vvc_pps_members.inc>
};
#undef VPQ_MEMBER0
#undef VPQ_MEMBER1
#undef VPQ_MEMBER2

static VPQJob *vpq_job(uint64_t h) { return (VPQJob *)(uintptr_t)h; }
bool ff_vpq_field(uint64_t h, uint64_t object, uint64_t tag, uint64_t i, uint64_t j,
                  uint64_t encoding, uint64_t width, uint64_t low, uint64_t high, uint64_t *value)
{
    const FFViveCBSMember *field = &vpq_members[tag];
    uint8_t *p = (uint8_t *)(uintptr_t)object + field->offset + i * field->stride[0] + j * field->stride[1];
    int subs[] = {field->stride[1] ? 2 : 1, i, j};
    return ffv_cbs_record_field(&vpq_job(h)->io, field, p, field->stride[0] ? subs : NULL,
                                encoding, width, low, high, value);
}

bool ff_vpq_ctu_get(uint64_t h, uint64_t axis, uint64_t index, uint64_t *v)
{ *v = vpq_job(h)->slice_ctu[axis][index]; return true; }
bool ff_vpq_ctu_set(uint64_t h, uint64_t axis, uint64_t index, uint64_t v)
{ vpq_job(h)->slice_ctu[axis][index] = v; return true; }
bool ff_vpq_heading(uint64_t h)
{ ff_cbs_trace_header(vpq_job(h)->io.ctx, "Picture Parameter Set"); return true; }
bool ff_vpq_lookup(uint64_t h, uint64_t id, uint64_t *object)
{
    CodedBitstreamH266Context *priv = vpq_job(h)->io.ctx->priv_data;
    *object = (uintptr_t)priv->sps[id];
    return true;
}
static int cbs_h266_read_nal_unit_header(CodedBitstreamContext *, GetBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_read_extension_data(CodedBitstreamContext *, GetBitContext *, H266RawExtensionData *);
static int cbs_h266_read_rbsp_trailing_bits(CodedBitstreamContext *, GetBitContext *);
static int cbs_h266_write_nal_unit_header(CodedBitstreamContext *, PutBitContext *, H266RawNALUnitHeader *, int);
static int cbs_h266_write_extension_data(CodedBitstreamContext *, PutBitContext *, H266RawExtensionData *);
static int cbs_h266_write_rbsp_trailing_bits(CodedBitstreamContext *, PutBitContext *);
#define VPQ_CHILD(name, ...) do { \
    s->error = s->gb ? cbs_h266_read_##name(s->ctx, s->gb, __VA_ARGS__) \
                     : cbs_h266_write_##name(s->ctx, s->pb, __VA_ARGS__); \
    return s->error >= 0; \
} while (0)
bool ff_vpq_nal(uint64_t h, uint64_t o, uint64_t expected)
{
    FFViveCBSSyntax *s = &vpq_job(h)->io;
    VPQ_CHILD(nal_unit_header, &((H266RawPPS *)(uintptr_t)o)->nal_unit_header, (int)expected);
}
bool ff_vpq_extension(uint64_t h, uint64_t o)
{
    FFViveCBSSyntax *s = &vpq_job(h)->io;
    VPQ_CHILD(extension_data, &((H266RawPPS *)(uintptr_t)o)->extension_data);
}
#undef VPQ_CHILD
bool ff_vpq_end(uint64_t h, uint64_t unused)
{
    FFViveCBSSyntax *s = &vpq_job(h)->io;
    s->error = s->gb ? cbs_h266_read_rbsp_trailing_bits(s->ctx, s->gb) :
                       cbs_h266_write_rbsp_trailing_bits(s->ctx, s->pb);
    return s->error >= 0;
}

bool ff_vpq_notice(uint64_t h, uint64_t code, uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                   uint64_t e, uint64_t f, uint64_t g, uint64_t k)
{
    void *log = vpq_job(h)->io.ctx->log_ctx;
    switch (code) {
    case 0: av_log(log, AV_LOG_ERROR, "SPS id %d not available.\n", (int)a); break;
    case 1: av_log(log, AV_LOG_ERROR, "Invalid dimensions: %ux%u not divisible by %u, MinCbSizeY = %u.\n", (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d); break;
    case 2: av_log(log, AV_LOG_ERROR, "Resolution change is not allowed, in max resolution (%ux%u) mismatched with pps(%ux%u).\n", (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d); break;
    case 3: av_log(log, AV_LOG_ERROR, "Invalid width(%u), ctb_size_y = %u, min_cb_size_y = %u.\n", (unsigned)a, (unsigned)b, (unsigned)c); break;
    case 4: av_log(log, AV_LOG_ERROR, "Conformance window flag should not true.\n"); break;
    case 5: av_log(log, AV_LOG_ERROR, "Invalid pps conformance window: (%u, %u, %u, %u), resolution is %ux%u, sub wxh is %ux%u.\n", (unsigned)a, (unsigned)b, (unsigned)c, (unsigned)d, (unsigned)e, (unsigned)f, (unsigned)g, (unsigned)k); break;
    case 6: av_log(log, AV_LOG_ERROR, "Invalid data: sps_ref_pic_resampling_enabled_flag is false, but pps_scaling_window_explicit_signalling_flag is true.\n"); break;
    case 7: av_log(log, AV_LOG_ERROR, "Tile column width(%d) exceeds picture width\n", (int)a); break;
    case 8: av_log(log, AV_LOG_ERROR, "Exceeded maximum tile columns (%d) (remaining size: %u)\n", (int)a, (unsigned)b); break;
    case 9: av_log(log, AV_LOG_ERROR, "Tile row height(%d) exceeds picture height\n", (int)a); break;
    case 10: av_log(log, AV_LOG_ERROR, "Exceeded maximum tile rows (%d) (remaining size: %u)\n", (int)a, (unsigned)b); break;
    case 11: av_log(log, AV_LOG_ERROR, "NumTilesInPic(%d) > than VVC_MAX_TILES_PER_AU(%d)\n", (int)a, (int)b); break;
    case 12: av_log(log, AV_LOG_ERROR, "pps_tile_idx_delta_val[i] shall not be equal to 0.\n"); break;
    }
    return true;
}
#endif
