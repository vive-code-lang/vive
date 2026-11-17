/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_AVC_SYNTAX_ADAPTER_H
#define FF_VIVE_AVC_SYNTAX_ADAPTER_H
#include <syntax_field.h>
#include <vive_avc_cbs_syntax.h>

typedef struct FFViveAVCSyntaxJob {
    FFViveCBSSyntax io;
    H264RawNALUnitHeader *header;
    void *unit;
} FFViveAVCSyntaxJob;

static FFViveAVCSyntaxJob *avcs_job(uint64_t handle)
{
    return (FFViveAVCSyntaxJob *)(uintptr_t)handle;
}

bool ff_avcs_fixed(uint64_t h, uint64_t tag, uint64_t width, uint64_t expected)
{
    static const char *const names[] = { "forbidden_zero_bit", "rbsp_stop_one_bit",
                                         "rbsp_alignment_zero_bit", "ff_byte" };
    int64_t value = expected;
    return ffv_cbs_syntax_field(&avcs_job(h)->io, FFV_CBS_U, width, names[tag], NULL,
                                expected, expected, &value);
}

bool ff_avcs_unsigned(uint64_t h, uint64_t tag, uint64_t width, uint64_t *out)
{
    FFViveAVCSyntaxJob *j = avcs_job(h);
    const char *name;
    uint8_t *member;
    switch (tag) {
    case 0: name = "nal_ref_idc"; member = &j->header->nal_ref_idc; break;
    case 1: name = "nal_unit_type"; member = &j->header->nal_unit_type; break;
    case 2: name = "svc_extension_flag"; member = &j->header->svc_extension_flag; break;
    case 3: name = "avc_3d_extension_flag"; member = &j->header->avc_3d_extension_flag; break;
    case 4: name = "primary_pic_type"; member = &((H264RawAUD *)j->unit)->primary_pic_type; break;
    default: av_unreachable("unknown AVC header field");
    }
    int64_t value = j->io.gb ? 0 : *member;
    if (!ffv_cbs_syntax_field(&j->io, FFV_CBS_SIMPLE, width, name, NULL, 0, 0, &value))
        return false;
    if (j->io.gb)
        *member = value;
    *out = value;
    return true;
}

bool ff_avcs_cursor(uint64_t h, uint64_t *position)
{
    FFViveCBSSyntax *s = &avcs_job(h)->io;
    *position = s->gb ? get_bits_count(s->gb) : put_bits_count(s->pb);
    return true;
}

bool ff_avcs_extension(uint64_t h, uint64_t *svc, uint64_t *avc3d)
{
    H264RawNALUnitHeader *header = avcs_job(h)->header;
    *svc = header->svc_extension_flag;
    *avc3d = header->avc_3d_extension_flag;
    return true;
}

bool ff_avcs_error(uint64_t h, uint64_t error, uint64_t value)
{
    FFViveCBSSyntax *s = &avcs_job(h)->io;
    static const char *const unsupported[] = { "SVC", "3DAVC", "MVC" };
    if (error) {
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "%s not supported.\n", unsupported[error - 1]);
        s->error = AVERROR_PATCHWELCOME;
    } else {
        av_log(s->ctx->log_ctx, AV_LOG_ERROR, "Invalid NAL unit type %d.\n", (int)value);
        s->error = AVERROR_INVALIDDATA;
    }
    return true;
}

bool ff_avcs_heading(uint64_t h, uint64_t kind)
{
    static const char *const headings[] = {
        [H264_NAL_SEI] = "Supplemental Enhancement Information", [H264_NAL_AUD] = "Access Unit Delimiter",
        [H264_NAL_END_SEQUENCE] = "End of Sequence", [H264_NAL_END_STREAM] = "End of Stream",
        [H264_NAL_FILLER_DATA] = "Filler Data",
    };
    ff_cbs_trace_header(avcs_job(h)->io.ctx, headings[kind]);
    return true;
}

bool ff_avcs_sei_list(uint64_t h)
{
    FFViveAVCSyntaxJob *j = avcs_job(h);
    SEIRawMessageList *list = &((H264RawSEI *)j->unit)->message_list;
    j->io.error = j->io.gb ? ff_cbs_sei_read_message_list(j->io.ctx, j->io.gb, list, 1)
                           : ff_cbs_sei_write_message_list(j->io.ctx, j->io.pb, list, 1);
    return j->io.error >= 0;
}

bool ff_avcs_filler_size(uint64_t h, uint64_t *count)
{
    *count = ((H264RawFiller *)avcs_job(h)->unit)->filler_size;
    return true;
}

bool ff_avcs_peek(uint64_t h, uint64_t *byte)
{
    *byte = show_bits(avcs_job(h)->io.gb, 8);
    return true;
}

bool ff_avcs_set_filler(uint64_t h, uint64_t count)
{
    ((H264RawFiller *)avcs_job(h)->unit)->filler_size = count;
    return true;
}

static int avcs_read_write_trailing(FFViveCBSSyntax cursor)
{
    FFViveAVCSyntaxJob j = { .io = cursor };
    return vive_avcs_trailing((uintptr_t)&j) ? 0 : j.io.error;
}

static int avcs_read_write_header(FFViveCBSSyntax cursor, H264RawNALUnitHeader *header, uint32_t mask)
{
    FFViveAVCSyntaxJob j = { .io = cursor, .header = header };
    return vive_avcs_header((uintptr_t)&j, mask) ? 0 : j.io.error;
}

static int avcs_read_write_aux(FFViveCBSSyntax cursor, H264RawNALUnitHeader *header,
                               void *unit, unsigned kind)
{
    FFViveAVCSyntaxJob j = { .io = cursor, .header = header, .unit = unit };
    return vive_avcs_aux((uintptr_t)&j, kind, !!cursor.gb) ? 0 : j.io.error;
}
#endif
