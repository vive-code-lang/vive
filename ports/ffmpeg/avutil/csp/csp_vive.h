/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include <vive_csp.h>
#include <csp_catalog.h>

const AVLumaCoefficients *av_csp_luma_coeffs_from_avcsp(enum AVColorSpace id)
{
    uint64_t row;
    return vive_csp_luma_row(id, &row) ? &fcsp_luma[row] : NULL;
}

const AVColorPrimariesDesc *av_csp_primaries_desc_from_id(enum AVColorPrimaries id)
{
    uint64_t row;
    return vive_csp_primary_row(id, &row) ? &fcsp_primaries[row] : NULL;
}

enum AVColorPrimaries av_csp_primaries_id_from_desc(const AVColorPrimariesDesc *desc)
{
    uint64_t id;
    av_assert0(vive_csp_match((const uint8_t *)desc, sizeof(*desc), HAVE_BIGENDIAN, &id));
    return (enum AVColorPrimaries)id;
}

static double fcsp_gamma(enum AVColorTransferCharacteristic trc, int eotf)
{
    uint64_t bits;
    av_assert0(vive_csp_gamma(trc, eotf, &bits));
    return av_int2double(bits);
}

double av_csp_approximate_trc_gamma(enum AVColorTransferCharacteristic trc)
{
    return fcsp_gamma(trc, 0);
}

double av_csp_approximate_eotf_gamma(enum AVColorTransferCharacteristic trc)
{
    return fcsp_gamma(trc, 1);
}
