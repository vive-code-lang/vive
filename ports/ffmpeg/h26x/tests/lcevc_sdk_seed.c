/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <LCEVC/lcevc_dec.h>

/* Give the SDK the same dither seed in both comparison executables. */
LCEVC_ReturnCode lcdf_seeded_init(LCEVC_DecoderHandle handle);
LCEVC_ReturnCode lcdf_seeded_init(LCEVC_DecoderHandle handle)
{
    LCEVC_ReturnCode status = LCEVC_ConfigureDecoderInt(handle, "dither_seed", 0x5345);
    return status == LCEVC_Success ? LCEVC_InitializeDecoder(handle) : status;
}
