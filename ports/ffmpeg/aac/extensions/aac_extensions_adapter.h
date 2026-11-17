/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_extensions.h>

typedef struct AACExtension {
    AACDecContext *ac;
    GetBitContext *gb;
    ChannelElement *previous;
    enum RawDataBlockType kind;
    uint8_t fill[256];
} AACExtension;

bool ff_aac_ext_read(uint64_t job, uint64_t width, uint64_t *bits)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    *bits = get_bits(x->gb, width);
    return true;
}

bool ff_aac_ext_skip(uint64_t job, uint64_t width)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    skip_bits_long(x->gb, width);
    return true;
}

bool ff_aac_ext_trace(uint64_t job, uint64_t kind, uint64_t count)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    if (x->ac->avctx->debug & FF_DEBUG_STARTCODE)
        av_log(x->ac->avctx, AV_LOG_DEBUG, "extension type: %d len:%d\n", (int)kind, (int)count);
    return true;
}

bool ff_aac_ext_pce(uint64_t job, uint64_t tag)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.pce_instance_tag = tag;
    return true;
}

bool ff_aac_ext_exclude(uint64_t job, uint64_t channel, uint64_t flag)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.exclude_mask[channel] = flag;
    return true;
}

bool ff_aac_ext_bands(uint64_t job, uint64_t extra, uint64_t interpolation)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.band_incr = extra;
    x->ac->che_drc.interpolation_scheme = interpolation;
    return true;
}

bool ff_aac_ext_top(uint64_t job, uint64_t band, uint64_t value)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.band_top[band] = value;
    return true;
}

bool ff_aac_ext_reference(uint64_t job, uint64_t level)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.prog_ref_level = level;
    return true;
}

bool ff_aac_ext_gain(uint64_t job, uint64_t band, uint64_t sign, uint64_t magnitude)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->che_drc.dyn_rng_sgn[band] = sign;
    x->ac->che_drc.dyn_rng_ctl[band] = magnitude;
    return true;
}

bool ff_aac_ext_text(uint64_t job)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    if (x->ac->avctx->debug & FF_DEBUG_PICT_INFO)
        av_log(x->ac->avctx, AV_LOG_DEBUG, "FILL:%s\n", x->fill);
    return true;
}

bool ff_aac_ext_delay(uint64_t job)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->avctx->internal->skip_samples = 1024;
    return true;
}

bool ff_aac_ext_config(uint64_t job, uint64_t *short_frame, uint64_t *sbr, uint64_t *ps, uint64_t *locked, uint64_t *trial, uint64_t *channels)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    const OutputConfiguration *oc = &x->ac->oc[1];
    *short_frame = oc->m4ac.frame_length_short;
    *sbr = oc->m4ac.sbr;
    *ps = oc->m4ac.ps;
    *locked = oc->status == OC_LOCKED;
    *trial = oc->status < OC_LOCKED;
    *channels = x->ac->avctx->ch_layout.nb_channels;
    return true;
}

bool ff_aac_ext_profile(uint64_t job, uint64_t stereo)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    OutputConfiguration *oc = &x->ac->oc[1];
    oc->m4ac.sbr = 1;
    x->ac->avctx->profile = stereo ? AV_PROFILE_AAC_HE_V2 : AV_PROFILE_AAC_HE;
    if (stereo) {
        oc->m4ac.ps = 1;
        ff_aac_output_configure(x->ac, oc->layout_map, oc->layout_map_tags, oc->status, 1);
    }
    return true;
}

bool ff_aac_ext_decode_sbr(uint64_t job, uint64_t crc, uint64_t count)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    x->ac->proc.sbr_decode_extension(x->ac, x->previous, x->gb, crc, count, x->kind);
    return true;
}

bool ff_aac_ext_message(uint64_t job, uint64_t code)
{
    AACExtension *x = (AACExtension *)(uintptr_t)job;
    switch (code) {
    case 0:
        av_log(x->ac->avctx, AV_LOG_ERROR, "SBR was found before the first channel element.\n");
        break;
    case 1:
        if (!x->ac->warned_960_sbr)
            avpriv_report_missing_feature(x->ac->avctx, "SBR with 960 frame length");
        x->ac->warned_960_sbr = 1;
        break;
    case 2:
        av_log(x->ac->avctx, AV_LOG_ERROR, "SBR signaled to be not-present but was found in the bitstream.\n");
        break;
    case 3:
        av_log(x->ac->avctx, AV_LOG_ERROR, "Implicit SBR was found with a first occurrence after the first frame.\n");
        break;
    case 4:
        if (!x->ac->warned_he_aac_mono)
            av_log(x->ac->avctx, AV_LOG_VERBOSE, "Treating HE-AAC mono as stereo.\n");
        x->ac->warned_he_aac_mono = 1;
        break;
    }
    return true;
}

static int decode_extension_payload(AACDecContext *ac, GetBitContext *gb, int bytes,
                                    ChannelElement *previous, enum RawDataBlockType kind)
{
    AACExtension x = { .ac = ac, .gb = gb, .previous = previous, .kind = kind };
    uint64_t used;
    return vive_aac_ext_payload((uintptr_t)&x, x.fill, sizeof(x.fill), bytes,
                                !!previous, &used) ? (int)used : AVERROR_INVALIDDATA;
}
