/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef HEVC_RBSP_ADAPTER_H
#define HEVC_RBSP_ADAPTER_H
#include <vive_hevc_rbsp.h>

typedef struct HRBSJob {
    CodedBitstreamContext *ctx;
    GetBitContext *gb, saved;
    PutBitContext *pb;
    H265RawNALUnitHeader *header;
    uint8_t *pic;
    uint32_t *filler;
    H265RawExtensionData *ext;
    SEIRawMessageList *messages;
    int error;
} HRBSJob;

static HRBSJob *hrbs_job(uint64_t h)
{
    return (HRBSJob *)(uintptr_t)h;
}

static int hrbs_result(const HRBSJob *j, bool ok)
{
    return ok ? 0 : j->error;
}

bool ff_vive_hrbs_token(uint64_t h, uint64_t field, uint64_t width, uint64_t low,
                        uint64_t high, uint64_t input, uint64_t *value)
{
    static const char *const names[] = {
        "forbidden_zero_bit", "nal_unit_type", "nuh_layer_id", "nuh_temporal_id_plus1",
        "rbsp_stop_one_bit", "rbsp_alignment_zero_bit", "alignment_bit_equal_to_one",
        "alignment_bit_equal_to_zero", "pic_type", "ff_byte", "extension_data",
    };
    HRBSJob *j = hrbs_job(h);
    uint32_t raw = input;
    j->error = j->gb ? ff_cbs_read_unsigned(j->ctx, j->gb, width, names[field], NULL, &raw, low, high)
                     : ff_cbs_write_unsigned(j->ctx, j->pb, width, names[field], NULL, raw, low, high);
    *value = raw;
    return j->error >= 0;
}

bool ff_vive_hrbs_member(uint64_t h, uint64_t id, uint64_t width, uint64_t lo, uint64_t hi)
{
    HRBSJob *j = hrbs_job(h);
    uint8_t *dest;
    switch (id) {
    case 1: dest = &j->header->nal_unit_type; break;
    case 2: dest = &j->header->nuh_layer_id; break;
    case 3: dest = &j->header->nuh_temporal_id_plus1; break;
    default: dest = j->pic; break;
    }
    uint64_t raw;
    if (!ff_vive_hrbs_token(h, id, width, lo, hi, j->gb ? 0 : *dest, &raw))
        return false;
    if (j->gb)
        *dest = raw;
    return true;
}

bool ff_vive_hrbs_position(uint64_t h, uint64_t *bit)
{
    HRBSJob *j = hrbs_job(h);
    *bit = j->gb ? get_bits_count(j->gb) : put_bits_count(j->pb);
    return true;
}

bool ff_vive_hrbs_heading(uint64_t h, uint64_t kind)
{
    static const char *const header[] = {
        [HEVC_NAL_AUD] = "Access Unit Delimiter",
        [HEVC_NAL_FD_NUT] = "Filler Data",
        [HEVC_NAL_SEI_PREFIX] = "Prefix Supplemental Enhancement Information",
        [HEVC_NAL_SEI_SUFFIX] = "Suffix Supplemental Enhancement Information",
    };
    ff_cbs_trace_header(hrbs_job(h)->ctx, header[kind]);
    return true;
}

bool ff_vive_hrbs_messages(uint64_t h, uint64_t prefix)
{
    HRBSJob *j = hrbs_job(h);
    j->error = j->gb ? ff_cbs_sei_read_message_list(j->ctx, j->gb, j->messages, prefix)
                     : ff_cbs_sei_write_message_list(j->ctx, j->pb, j->messages, prefix);
    return j->error >= 0;
}

bool ff_vive_hrbs_is_filler(uint64_t h, uint64_t *present)
{
    *present = show_bits(hrbs_job(h)->gb, 8) == 255;
    return true;
}

bool ff_vive_hrbs_filler_size(uint64_t h, uint64_t *count)
{
    *count = *hrbs_job(h)->filler;
    return true;
}

bool ff_vive_hrbs_set_filler(uint64_t h, uint64_t count)
{
    *hrbs_job(h)->filler = count;
    return true;
}

bool ff_vive_hrbs_save(uint64_t h)
{
    HRBSJob *j = hrbs_job(h);
    j->saved = *j->gb;
    return true;
}

bool ff_vive_hrbs_rewind(uint64_t h)
{
    HRBSJob *j = hrbs_job(h);
    *j->gb = j->saved;
    return true;
}

bool ff_vive_hrbs_more(uint64_t h, uint64_t *more)
{
    *more = ff_cbs_h2645_read_more_rbsp_data(hrbs_job(h)->gb);
    return true;
}

bool ff_vive_hrbs_skip(uint64_t h)
{
    skip_bits(hrbs_job(h)->gb, 1);
    return true;
}

bool ff_vive_hrbs_ext_size(uint64_t h, uint64_t *length)
{
    *length = hrbs_job(h)->ext->bit_length;
    return true;
}

bool ff_vive_hrbs_set_ext(uint64_t h, uint64_t length)
{
    hrbs_job(h)->ext->bit_length = length;
    return true;
}

bool ff_vive_hrbs_ext_alloc(uint64_t h, uint64_t size)
{
    HRBSJob *j = hrbs_job(h);
    j->ext->data_ref = av_buffer_allocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!j->ext->data_ref) {
        j->error = AVERROR(ENOMEM);
        return false;
    }
    j->ext->data = j->ext->data_ref->data;
    return true;
}

bool ff_vive_hrbs_byte(uint64_t h, uint64_t index, uint64_t *value)
{
    *value = hrbs_job(h)->ext->data[index];
    return true;
}

bool ff_vive_hrbs_store(uint64_t h, uint64_t index, uint64_t value)
{
    hrbs_job(h)->ext->data[index] = value;
    return true;
}

static int hrbs_align(HRBSJob *j, unsigned first)
{
    uint64_t start, count;
    ff_vive_hrbs_position((uintptr_t)j, &start);
    vive_hevc_rbsp_padding(start, &count);
    return hrbs_result(j, vive_hevc_rbsp_align((uintptr_t)j, first, count));
}

static int hrbs_payload(HRBSJob *j, unsigned kind)
{
    return hrbs_result(j, vive_hevc_rbsp_payload((uintptr_t)j, kind, !!j->pb));
}
#endif

/* FFmpeg includes the syntax template once for each cursor type. */
#undef HRBS_CONTEXT
#ifdef READ
#define HRBS_CONTEXT { .ctx = ctx, .gb = rw, .error = AVERROR_BUG }
#else
#define HRBS_CONTEXT { .ctx = ctx, .pb = rw, .error = AVERROR_BUG }
#endif
