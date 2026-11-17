/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct HPSMember {
    const char *label;
    size_t offset, size, stride[5];
    bool sign;
} HPSMember;

#define HPS_DESC(n, t, f, label, elem, ...) [HPS_##n] = {label, offsetof(t, f), sizeof(elem), \
    {__VA_ARGS__}, _Generic((elem), int8_t: true, int16_t: true, int32_t: true, default: false)},
#define HPS_E(t, f) (((t *)0)->f)
#define HPS_MEMBER0(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f),0)
#define HPS_MEMBER1(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f)[0],sizeof(HPS_E(t,f)[0]))
#define HPS_MEMBER2(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f)[0][0],sizeof(HPS_E(t,f)[0]),sizeof(HPS_E(t,f)[0][0]))
#define HPS_MEMBER3(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f)[0][0][0],sizeof(HPS_E(t,f)[0]),sizeof(HPS_E(t,f)[0][0]),sizeof(HPS_E(t,f)[0][0][0]))
#define HPS_MEMBER4(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f)[0][0][0][0],sizeof(HPS_E(t,f)[0]),sizeof(HPS_E(t,f)[0][0]),sizeof(HPS_E(t,f)[0][0][0]),sizeof(HPS_E(t,f)[0][0][0][0]))
#define HPS_MEMBER5(n,t,f,l) HPS_DESC(n,t,f,l,HPS_E(t,f)[0][0][0][0][0],sizeof(HPS_E(t,f)[0]),sizeof(HPS_E(t,f)[0][0]),sizeof(HPS_E(t,f)[0][0][0]),sizeof(HPS_E(t,f)[0][0][0][0]),sizeof(HPS_E(t,f)[0][0][0][0][0]))
#define HPS_LABEL(n,text) [HPS_##n] = { .label = text },
static const HPSMember hps_members[] = {
#include <hevc_ps_members.inc>
};
#undef HPS_LABEL
#undef HPS_MEMBER0
#undef HPS_MEMBER1
#undef HPS_MEMBER2
#undef HPS_MEMBER3
#undef HPS_MEMBER4
#undef HPS_MEMBER5
#undef HPS_E
#undef HPS_DESC

static HPSJob *hps_job(uint64_t h) { return (HPSJob *)(uintptr_t)h; }
static bool hps_status(HPSJob *j, int error)
{
    if (error >= 0)
        return true;
    j->error = error;
    return false;
}

static void *hps_addr(uint64_t obj, const HPSMember *f, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    return (uint8_t *)(uintptr_t)obj + f->offset + a * f->stride[0] + b * f->stride[1] +
           c * f->stride[2] + d * f->stride[3] + e * f->stride[4];
}

static uint64_t hps_load(const void *ptr, const HPSMember *f)
{
    if (f->size == 1) {
        uint8_t v; memcpy(&v, ptr, 1);
        return f->sign ? (uint64_t)(int8_t)v : v;
    }
    if (f->size == 2) {
        uint16_t v; memcpy(&v, ptr, 2);
        return f->sign ? (uint64_t)(int16_t)v : v;
    }
    uint32_t v; memcpy(&v, ptr, 4);
    return f->sign ? (uint64_t)(int32_t)v : v;
}

static void hps_store(void *ptr, const HPSMember *f, uint64_t n)
{
    if (f->size == 1) { uint8_t  v = n; memcpy(ptr, &v, 1); }
    else if (f->size == 2) { uint16_t v = n; memcpy(ptr, &v, 2); }
    else { uint32_t v = n; memcpy(ptr, &v, 4); }
}

bool ff_hps_location(uint64_t obj, uint64_t f, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t *out)
{
    *out = (uintptr_t)hps_addr(obj, &hps_members[f], a, b, c, d, e);
    return true;
}
bool ff_hps_value(uint64_t obj, uint64_t f, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t *out)
{
    *out = hps_load(hps_addr(obj, &hps_members[f], a, b, c, d, e), &hps_members[f]);
    return true;
}
bool ff_hps_store(uint64_t obj, uint64_t f, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t value)
{
    hps_store(hps_addr(obj, &hps_members[f], a, b, c, d, e), &hps_members[f], value);
    return true;
}

bool ff_hps_writing(uint64_t h, uint64_t *out) { *out = hps_job(h)->pb != NULL; return true; }

bool ff_hps_mismatch(uint64_t h, uint64_t f, uint64_t value, uint64_t expected)
{
    HPSJob *j = hps_job(h);
    av_log(j->ctx->log_ctx, AV_LOG_ERROR, "%s does not match inferred value: %"PRId64", but should be %"PRId64".\n",
           hps_members[f].label, (int64_t)value, (int64_t)expected);
    return true;
}

bool ff_hps_field(uint64_t h, uint64_t obj, uint64_t index, uint64_t mode, uint64_t width,
                  uint64_t low, uint64_t high, uint64_t count, uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e)
{
    HPSJob *j = hps_job(h);
    const HPSMember *m = &hps_members[index];
    const char *name = m->label;
    const int dims[] = {count, a, b, c, d, e};
    const int *subs = count ? dims : NULL;
    void *p = hps_addr(obj, m, a, b, c, d, e);
    uint32_t value;
    int32_t signed_value;
    int err;
    if (j->gb) {
        switch (mode) {
        case 0: err = ff_cbs_read_simple_unsigned(j->ctx, j->gb, width, name, &value); break;
        case 1: err = ff_cbs_read_unsigned(j->ctx, j->gb, width, name, subs, &value, low, high); break;
        case 2: err = ff_cbs_read_ue_golomb(j->ctx, j->gb, name, subs, &value, low, high); break;
        default:
            err = ff_cbs_read_se_golomb(j->ctx, j->gb, name, subs, &signed_value, (int32_t)low, (int32_t)high);
            if (err >= 0) value = signed_value;
        }
        if (err >= 0) hps_store(p, m, value);
    } else {
        value = hps_load(p, m);
        switch (mode) {
        case 0: err = ff_cbs_write_simple_unsigned(j->ctx, j->pb, width, name, value); break;
        case 1: err = ff_cbs_write_unsigned(j->ctx, j->pb, width, name, subs, value, low, high); break;
        case 2: err = ff_cbs_write_ue_golomb(j->ctx, j->pb, name, subs, value, low, high); break;
        default: err = ff_cbs_write_se_golomb(j->ctx, j->pb, name, subs, (int32_t)value, (int32_t)low, (int32_t)high);
        }
    }
    return hps_status(j, err);
}

bool ff_hps_fixed(uint64_t h, uint64_t index, uint64_t width, uint64_t expected)
{
    HPSJob *j = hps_job(h);
    const char *name = hps_members[index].label;
    uint32_t v;
    int err = j->gb ? ff_cbs_read_unsigned(j->ctx, j->gb, width, name, NULL, &v, expected, expected)
                    : ff_cbs_write_unsigned(j->ctx, j->pb, width, name, NULL, expected, expected, expected);
    return hps_status(j, err);
}

bool ff_hps_header(uint64_t h, uint64_t id)
{
    static const char *const names[] = {"Video Parameter Set", "Sequence Parameter Set", "Picture Parameter Set"};
    ff_cbs_trace_header(hps_job(h)->ctx, names[id]);
    return true;
}

bool ff_hps_notice(uint64_t h, uint64_t id, uint64_t a, uint64_t b, uint64_t c)
{
    static const char *const text[] = {
        "Invalid stream: short-term ref pic set %d contains too many pictures.\n",
        "VPS missing for PPS Multilayer Extension.\n",
        "Invalid stream: vps_temporal_id_nesting_flag must be 1 if vps_max_sub_layers_minus1 is 0.\n",
        "VPS id %d not available.\n",
        "Invalid stream: sps_temporal_id_nesting_flag must be 1 if vps_temporal_id_nesting_flag is 1.\n",
        "Invalid stream: sps_temporal_id_nesting_flag must be 1 if sps_max_sub_layers_minus1 is 0.\n",
        "Invalid dimensions: %ux%u not divisible by MinCbSizeY = %u.\n",
        "SPS id %d not available.\n",
    };
    av_log(hps_job(h)->ctx->log_ctx, AV_LOG_ERROR, text[id], (unsigned)a, (unsigned)b, (unsigned)c);
    return true;
}
bool ff_hps_unsupported(uint64_t h) { hps_job(h)->error = AVERROR_PATCHWELCOME; return true; }
bool ff_hps_lookup(uint64_t h, uint64_t kind, uint64_t id, uint64_t *out)
{
    CodedBitstreamH265Context *s = hps_job(h)->ctx->priv_data;
    *out = kind ? (uintptr_t)s->sps[id] : (uintptr_t)s->vps[id];
    return true;
}
bool ff_hps_active(uint64_t h, uint64_t kind, uint64_t *out)
{
    CodedBitstreamH265Context *s = hps_job(h)->ctx->priv_data;
    *out = kind ? (uintptr_t)s->active_sps : (uintptr_t)s->active_vps;
    return true;
}
bool ff_hps_set_active(uint64_t h, uint64_t kind, uint64_t ptr)
{
    CodedBitstreamH265Context *s = hps_job(h)->ctx->priv_data;
    if (kind) s->active_sps = (const H265RawSPS *)(uintptr_t)ptr;
    else s->active_vps = (const H265RawVPS *)(uintptr_t)ptr;
    return true;
}
bool ff_hps_nal(uint64_t h, uint64_t obj, uint64_t kind)
{
    HPSJob *j = hps_job(h);
    H265RawNALUnitHeader *header = (void *)(uintptr_t)obj;
    return hps_status(j, j->gb ? cbs_h265_read_nal_unit_header(j->ctx, j->gb, header, kind)
                               : cbs_h265_write_nal_unit_header(j->ctx, j->pb, header, kind));
}
bool ff_hps_extension(uint64_t h, uint64_t obj)
{
    HPSJob *j = hps_job(h);
    H265RawExtensionData *ext = (void *)(uintptr_t)obj;
    return hps_status(j, j->gb ? cbs_h265_read_extension_data(j->ctx, j->gb, ext)
                               : cbs_h265_write_extension_data(j->ctx, j->pb, ext));
}
bool ff_hps_trailing(uint64_t h)
{
    HPSJob *j = hps_job(h);
    return hps_status(j, j->gb ? cbs_h265_read_rbsp_trailing_bits(j->ctx, j->gb)
                               : cbs_h265_write_rbsp_trailing_bits(j->ctx, j->pb));
}
bool ff_hps_bad_reference(uint64_t h)
{
    av_assert0(0 && "Invalid cached HEVC reference picture set");
    return false;
}
