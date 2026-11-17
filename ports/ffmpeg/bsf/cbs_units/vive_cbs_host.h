/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_job.h>

ViveCBSJob ff_vive_cbs_begin(AVBSFContext *bsf, AVPacket *packet,
                             CodedBitstreamContext **input, CodedBitstreamContext **output,
                             CodedBitstreamFragment *fragment)
{
    return (ViveCBSJob){ bsf, packet, input, output, fragment, AVERROR(EINVAL) };
}

bool ff_vive_cbs_open_input(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_init(j->input, j->bsf->par_in->codec_id, j->bsf));
}

bool ff_vive_cbs_receive(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_bsf_get_packet_ref(j->bsf, j->packet));
}

bool ff_vive_cbs_read_extra(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_read_extradata(*j->input, j->fragment, j->bsf->par_in));
}

bool ff_vive_cbs_read_side(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_read_packet_side_data(*j->input, j->fragment, j->packet));
}

bool ff_vive_cbs_read_packet(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_read_packet(*j->input, j->fragment, j->packet));
}

bool ff_vive_cbs_write_extra(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_write_extradata(*j->output, j->bsf->par_out, j->fragment));
}

bool ff_vive_cbs_write_packet(uint64_t ref)
{
    ViveCBSJob *j = vive_cbs_job(ref);
    return vive_cbs_status(j, ff_cbs_write_packet(*j->output, j->packet, j->fragment));
}

bool ff_vive_cbs_has_side(uint64_t ref, uint64_t *present)
{
    *present = av_packet_get_side_data(vive_cbs_job(ref)->packet, AV_PKT_DATA_NEW_EXTRADATA, NULL) != NULL;
    return true;
}

bool ff_vive_cbs_unit_count(uint64_t ref, uint64_t *count)
{
    *count = vive_cbs_job(ref)->fragment->nb_units;
    return true;
}

bool ff_vive_cbs_unit_type(uint64_t ref, uint64_t index, uint64_t *kind)
{
    *kind = vive_cbs_job(ref)->fragment->units[index].type;
    return true;
}

bool ff_vive_cbs_reset(uint64_t ref)
{
    ff_cbs_fragment_reset(vive_cbs_job(ref)->fragment);
    return true;
}

bool ff_vive_cbs_unref(uint64_t ref)
{
    av_packet_unref(vive_cbs_job(ref)->packet);
    return true;
}

bool ff_vive_cbs_notice(uint64_t ref, uint64_t message)
{
    static const struct { int level; const char *text; } messages[] = {
        { AV_LOG_ERROR, "Exactly one of pass_types or remove_types is required.\n" },
        { AV_LOG_ERROR, "Failed to parse pass_types.\n" },
        { AV_LOG_ERROR, "Failed to parse remove_types.\n" },
        { AV_LOG_ERROR, "Failed to read extradata.\n" },
        { AV_LOG_ERROR, "Failed to write extradata.\n" },
        { AV_LOG_ERROR, "Failed to read packet.\n" },
        { AV_LOG_ERROR, "Failed to write packet.\n" },
        { AV_LOG_INFO,  "Extradata\n" },
        { AV_LOG_INFO,  "Side data:\n" },
        { AV_LOG_INFO,  "Payload:\n" },
        { AV_LOG_ERROR, "Failed to read extradata from packet side data.\n" },
        { AV_LOG_ERROR, "Failed to write extradata into packet side data.\n" },
        { AV_LOG_ERROR, "Failed to read access unit from packet.\n" },
        { AV_LOG_ERROR, "No NAL unit found in packet.\n" },
        { AV_LOG_ERROR, "Failed to write access unit into packet.\n" },
    };
    av_log(vive_cbs_job(ref)->bsf, messages[message].level, "%s", messages[message].text);
    return true;
}
