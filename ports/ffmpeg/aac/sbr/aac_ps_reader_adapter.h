/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_sbr.h>
#include <aac_sbr_codebooks.h>
#include "libavcodec/aac/aacdec_tab.h"

bool ff_vive_aac_sbr_install_book(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_aac_sbr_install_book(uint64_t handle, uint64_t index, uint64_t offset, uint64_t count, uint64_t depth)
{
    FFViveAACBooks *b = (FFViveAACBooks *)(uintptr_t)handle;
    b->dest[index] = ff_vlc_init_tables_from_lengths(b->workspace, depth, count,
                        (const int8_t *)&b->codes[offset][1], 2, &b->codes[offset][0],
                        2, 1, b->bias[index], 0);
    return true;
}

bool ff_vive_aac_sbr_symbol(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_aac_sbr_symbol(uint64_t reader, uint64_t pos, uint64_t table, uint64_t depth,
                            uint64_t *next, uint64_t *delta)
{
    GetBitContext gb = *(const GetBitContext *)(uintptr_t)reader;
    skip_bits_long(&gb, (int)pos - get_bits_count(&gb));
    *delta = depth == 2 ? (int64_t)get_vlc2(&gb, ff_aac_sbr_vlc[table], 9, 2)
                        : (int64_t)get_vlc2(&gb, ff_aac_sbr_vlc[table], 9, 3);
    *next = get_bits_count(&gb);
    return true;
}

typedef struct FFVivePSReader {
    PSCommonContext *ps;
    GetBitContext bits;
    void *log;
} FFVivePSReader;

static inline FFVivePSReader *ps_reader(uint64_t ctx)
{
    return (FFVivePSReader *)(uintptr_t)ctx;
}

#define PS_GET(field) \
    bool ff_vive_ps_get_##field(uint64_t, uint64_t *); \
    bool ff_vive_ps_get_##field(uint64_t ctx, uint64_t *out) \
    { *out = (int64_t)ps_reader(ctx)->ps->field; return true; }
#define PS_SET(field) \
    bool ff_vive_ps_set_##field(uint64_t, uint64_t); \
    bool ff_vive_ps_set_##field(uint64_t ctx, uint64_t value) \
    { ps_reader(ctx)->ps->field = (int)value; return true; }
#define PS_RW(field) PS_GET(field) PS_SET(field)
PS_RW(enable_iid)
PS_RW(iid_quant)
PS_RW(nr_iid_par)
PS_RW(nr_ipdopd_par)
PS_RW(enable_icc)
PS_RW(nr_icc_par)
PS_RW(enable_ext)
PS_RW(num_env)
PS_RW(enable_ipdopd)
PS_RW(is34bands)
PS_SET(start)
PS_SET(icc_mode)
PS_SET(frame_class)
PS_SET(num_env_old)
PS_SET(is34bands_old)
#undef PS_RW
#undef PS_SET
#undef PS_GET

bool ff_vive_ps_bits(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ps_skip(uint64_t, uint64_t);
bool ff_vive_ps_pos(uint64_t, uint64_t *);
bool ff_vive_ps_vlc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ps_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ps_read_parameter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ps_write_parameter(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ps_copy_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_ps_clear_table(uint64_t, uint64_t);
bool ff_vive_ps_border(uint64_t, uint64_t, uint64_t);

bool ff_vive_ps_bits(uint64_t ctx, uint64_t width, uint64_t *value)
{
    GetBitContext *gb = &ps_reader(ctx)->bits;
    *value = width == 1 ? get_bits1(gb) : get_bits(gb, width);
    return true;
}
bool ff_vive_ps_skip(uint64_t ctx, uint64_t width)
{
    skip_bits(&ps_reader(ctx)->bits, width);
    return true;
}
bool ff_vive_ps_pos(uint64_t ctx, uint64_t *value)
{
    *value = get_bits_count(&ps_reader(ctx)->bits);
    return true;
}
bool ff_vive_ps_vlc(uint64_t ctx, uint64_t table, uint64_t width, uint64_t depth, uint64_t *value)
{
    *value = (int64_t)get_vlc2(&ps_reader(ctx)->bits, vlc_ps[table], width, depth);
    return true;
}

static inline int8_t (*ps_parameters(PSCommonContext *ps, unsigned kind))[PS_MAX_NR_IIDICC]
{
    switch (kind) {
    case 0: return ps->iid_par;
    case 1: return ps->icc_par;
    case 2: return ps->ipd_par;
    default: return ps->opd_par;
    }
}
bool ff_vive_ps_read_parameter(uint64_t ctx, uint64_t kind, uint64_t e, uint64_t b, uint64_t *value)
{
    *value = (int64_t)ps_parameters(ps_reader(ctx)->ps, kind)[e][b];
    return true;
}
bool ff_vive_ps_write_parameter(uint64_t ctx, uint64_t kind, uint64_t e, uint64_t b, uint64_t value)
{
    ps_parameters(ps_reader(ctx)->ps, kind)[e][b] = (int8_t)value;
    return true;
}
bool ff_vive_ps_copy_row(uint64_t ctx, uint64_t kind, uint64_t dst, uint64_t src)
{
    int8_t (*p)[PS_MAX_NR_IIDICC] = ps_parameters(ps_reader(ctx)->ps, kind);
    memcpy(p[dst], p[src], sizeof(*p));
    return true;
}
bool ff_vive_ps_clear_table(uint64_t ctx, uint64_t kind)
{
    PSCommonContext *ps = ps_reader(ctx)->ps;
    memset(ps_parameters(ps, kind), 0, sizeof(ps->iid_par));
    return true;
}
bool ff_vive_ps_border(uint64_t ctx, uint64_t envelope, uint64_t value)
{
    ps_reader(ctx)->ps->border_position[envelope] = (int)value;
    return true;
}
bool ff_vive_ps_report(uint64_t ctx, uint64_t reason, uint64_t a, uint64_t b)
{
    static const char *const messages[] = {
        "iid_mode %d is reserved.\n", "icc_mode %d is reserved.\n",
        "illegal iid\n", "illegal icc\n", "border_position non monotone.\n",
        "iid_par invalid\n", "icc_par invalid\n", "ps extension overflow %d\n",
        "Expected to read %d PS bits actually read %d.\n",
    };
    av_log(ps_reader(ctx)->log, AV_LOG_ERROR, messages[reason], (int)a, (int)b);
    return true;
}

int ff_ps_read_data(void *logctx, GetBitContext *gb, PSCommonContext *ps, int bits_left)
{
    FFVivePSReader reader = { ps, *gb, logctx };
    uint64_t count;
    vive_aac_ps_read((uintptr_t)&reader, (int64_t)bits_left, PS_BASELINE, &count);
    skip_bits_long(gb, (int)count);
    return (int)count;
}
